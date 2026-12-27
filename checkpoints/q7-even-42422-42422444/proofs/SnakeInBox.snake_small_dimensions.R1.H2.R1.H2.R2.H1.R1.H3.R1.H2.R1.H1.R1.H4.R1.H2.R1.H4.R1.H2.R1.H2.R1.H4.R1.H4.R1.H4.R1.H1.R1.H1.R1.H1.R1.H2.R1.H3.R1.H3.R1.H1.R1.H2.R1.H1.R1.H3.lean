import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32856 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159515033676) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 1035947767908483124) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 1130514567077117972) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 101165002588180) (lf 2007229) (lf 2007229))) (node (node (lf 900803498022609030) (lf 100065759707190) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 65425170161687) (lf 9150503897146556252218) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675210) (lf 1130534359360454692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440941) (lf 909820588586516522) (lf 3440941) (lf 3440941))) (node (node (lf 117108257235077) (lf 14630469672) (lf 117108257235077) (lf 117108257235077)) (node (lf 13624729795) (lf 8486529204579442917448) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 1130525565549002822) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)) (node (node (lf 11476983971) (lf 8412634126500250615852) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1103472077786349576) (lf 57729259970569) (lf 57729259970569)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1116987274916986924))) (node (node (node (lf 1204359) (lf 1035947770391609434) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 837769593363054646) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 138001058545686) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 909828289865531414) (lf 3318163) (lf 3318163))) (node (node (lf 112711552835717) (lf 954875281389813836) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 1116994970625966138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778329) (lf 1130511270018580522) (lf 778329) (lf 778329)) (node (lf 3473723) (lf 107764488208452) (lf 3473723) (lf 3473723))) (node (node (lf 12282175639) (lf 1117004865827602472) (lf 12282175639) (lf 12282175639)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830516477995) (lf 16442523736) (lf 58830516477995) (lf 58830516477995)) (lf 3506553)) (node (node (lf 125905692565637) (lf 1035922479409578028) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 137997836746760) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 7010456379322219577356) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136348770959412))) (node (node (node (lf 4630618117) (lf 94568200896552) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 9150485880549023481910) (lf 16040452267) (lf 16040452267)) (node (lf 14967005335) (lf 1130500273828397082) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 6494001601647080685604) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 11543085096) (lf 1302663) (lf 1302663)) (node (lf 105015911276715) (lf 125358553464916) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 134702926594110) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440973) (lf 999906875724660804) (lf 3440973) (lf 3440973))) (node (node (lf 6107127827) (lf 136347495776296) (lf 6107127827) (lf 6107127827)) (node (lf 8412670172895966150788) (lf 1035944470984310868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 738665111048454152) (lf 15906676941) (lf 15906676941)) (lf 3506559)) (node (node (lf 819750800901554310) (lf 102261695397940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 1130500272888872972) (lf 59928551710733) (lf 59928551710733)) (node (lf 2040055) (lf 882806691430170636) (lf 2040055) (lf 2040055)) (lf 102263910383674))) (node (node (node (lf 1122439) (lf 918828892184739884) (lf 1122439) (lf 1122439)) (node (lf 3959873587) (lf 109963645616186) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130500274499485732) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 5570256915) (lf 126450682724392) (lf 5570256915) (lf 5570256915)) (node (lf 105015911309487) (lf 15436071014) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 134702925807678) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)) (node (node (lf 156132396138508) (lf 102266124582956) (lf 156132396138508) (lf 156132396138508)) (node (lf 1646665) (lf 1117018060370149476) (lf 1646665) (lf 1646665)) (node (lf 15973843120) (lf 891813890416492552) (lf 15973843120) (lf 15973843120)) (lf 119856096297000)) (node (node (lf 58827831877675) (lf 109958276907060) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1103464382010146836) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 7010456383720266088468) (lf 1007707) (lf 1007707)) (lf 16644104312)))) (node (node (node (node (lf 155659) (lf 1026937272333533268) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 1035953265466703924) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1130525562193559572) (lf 6107603027) (lf 6107603027)) (node (lf 9445858999802391134396) (lf 855765300040679444) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 352267) (lf 13423018056) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 9150539925943575281722) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1130507971215212582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178801) (lf 93465468403754) (lf 3178801) (lf 3178801))) (node (node (lf 116558232961156) (lf 16643981352) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 9150620998433449492552) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 134703731048522) (lf 66527500754985) (lf 66527500754985)) (lf 3539307)) (node (node (lf 15235113123) (lf 918828890439909420) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 1103475376321282056) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007251) (lf 7010429357724455305228) (lf 2007251) (lf 2007251)) (lf 1138740))) (node (node (node (lf 1335435) (lf 1035953265466703883) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 116560447045686) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486623812) (lf 1130514567211335702) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 82470352125974) (lf 3178761) (lf 3178761))) (node (node (lf 918828891648401546) (lf 981901277200597076) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 136901614297241) (lf 125357748158536) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 134701583630378) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 1071965575314260038) (lf 3277119) (lf 3277119))) (node (node (lf 6715326495144419672198) (lf 1117009263874179112) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 112713432342661) (lf 1035940071595622476) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288167125515646877738) (lf 134706147213416) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375485)) (node (node (lf 125355399856260) (lf 94566456573996) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813212455107) (lf 134699302060040) (lf 113813212455107) (lf 113813212455107)) (node (lf 958517) (lf 693631314334793740) (lf 958517) (lf 958517)) (lf 918834388870463542))) (node (node (node (lf 11074084997) (lf 1245224) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 9150503894947532996662) (lf 1450033) (lf 1450033)) (node (lf 16577716375) (lf 1103489671180615706) (lf 16577716375) (lf 16577716375)) (node (lf 3162391) (lf 747687705076613156) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 1035922479140667432) (lf 1695903) (lf 1695903)) (node (lf 9224227824150620029082) (lf 14228111444) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678058756990325784612) (lf 138001998348358) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178833) (lf 108857557385286) (lf 3178833) (lf 3178833))) (node (node (lf 120407194820755) (lf 11543150636) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 8486529214475047567450) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 6494001586253917896712) (lf 69826438324327) (lf 69826438324327)) (lf 112160387719244)) (node (node (lf 8486322024707295297670) (lf 13690830900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531386380) (lf 1103489670241091596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023607) (lf 101164465848332) (lf 2023607) (lf 2023607)) (lf 13691314252))) (node (node (node (lf 1122313) (lf 1116987275789402156) (lf 1122313) (lf 1122313)) (node (lf 12550824099) (lf 125356808634426) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002698) (lf 1103489671851704356) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162407) (lf 101166210482214) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 900819985864507432) (lf 14161191059) (lf 14161191059)) (node (lf 105015844192414) (lf 7822338331533634011208) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407143526567) (lf 1130534361105285182) (lf 131407143526567) (lf 131407143526567)) (lf 3408225)) (node (node (lf 12819095703) (lf 112161729380396) (lf 12819095703) (lf 12819095703)) (node (lf 40136939708425) (lf 137999850315814) (lf 40136939708425) (lf 40136939708425)) (node (lf 958563) (lf 882780299124572168) (lf 958563) (lf 958563)) (lf 136348770959400)) (node (node (lf 90068884532267570048622602) (lf 981896874993221684) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 1103472078591655956) (lf 7449747535) (lf 7449747535)) (node (lf 1007725) (lf 693635712381304852) (lf 1007725) (lf 1007725)) (lf 1138814)))) (node (node (node (node (lf 548883) (lf 1035944471856726100) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 1117019159478976564) (lf 103915728511141) (lf 103915728511141)) (node (lf 12470404363979179180050) (lf 1103472078725873686) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 14093884496544902529086) (lf 909808494495481876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400971) (lf 15302066276) (lf 1400971) (lf 1400971)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510666338508) (lf 134701315194918) (lf 121510666338508) (lf 121510666338508)) (node (lf 3424565) (lf 891817192172601406) (lf 3424565) (lf 3424565))) (node (node (lf 152833659912198) (lf 1026930672914726952) (lf 152833659912198) (lf 152833659912198)) (node (lf 55531042054213) (lf 1117002667207360584) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139051561) (lf 1130534361910591562) (lf 57731139051561) (lf 57731139051561)) (lf 3359091)) (node (node (lf 55528894275619) (lf 9150539918246993887276) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514207752328) (lf 138001058430984) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 666609716570521612) (lf 2023635) (lf 2023635)) (lf 119852807651339))) (node (node (node (lf 1597603) (lf 125353654730852) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 12214681654) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1130525562327777302) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 7305676349792728727578) (lf 3293449) (lf 3293449))) (node (node (lf 1216014783430606854) (lf 1117009266021957716) (lf 1216014783430606854) (lf 1216014783430606854)) (node (lf 136351858475160) (lf 13422805064) (lf 136351858475160) (lf 136351858475160)) (node (lf 15504023779) (lf 138000118644778) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 130854232637520) (lf 3162439) (lf 3162439))) (node (node (lf 101715094446217) (lf 119855223881768) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377247941) (lf 1117004866230616140) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315742797) (lf 828739306377019400) (lf 7315742797) (lf 7315742797)) (lf 3473789)) (node (node (lf 56628540153895) (lf 954863182198259764) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 1130484879725854732) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 7453223273088327909388) (lf 2023543) (lf 2023543)) (lf 12483354682))) (node (node (node (lf 13221601413) (lf 119856968712232) (lf 13221601413) (lf 13221601413)) (node (lf 11879702701) (lf 954863185017077814) (lf 11879702701) (lf 11879702701)) (node (lf 135254830104726) (lf 137999044706330) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293463) (lf 792723701350400036) (lf 3293463) (lf 3293463))) (node (node (lf 11879456909) (lf 100059182432296) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 16845832272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375445) (lf 111057654448202) (lf 3375445) (lf 3375445))) (node (node (lf 981871590588432522) (lf 1026915279751774252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 113812943986883) (lf 9150621008329054142554) (lf 113812943986883) (lf 113812943986883)) (node (lf 13503516619794991923246) (lf 747672311913824264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94560953106443)) (node (node (lf 26940786663433) (lf 15435874356) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 134699570298892) (lf 121509793849485) (lf 121509793849485)) (node (lf 1693419988264583256) (lf 909804097522712588) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 14227767307))) (node (node (node (lf 9740205152082650513412) (lf 125354526933044) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460461703188) (lf 12483280954) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350219) (lf 1130514568150859812) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326247) (lf 91266445082662) (lf 3326247) (lf 3326247))) (node (node (lf 12013756563) (lf 1035927976698888232) (lf 12013756563) (lf 12013756563)) (node (lf 1597507) (lf 918844283602698312) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 134703328460868) (lf 131407143297191) (lf 131407143297191)) (lf 3457381)) (node (node (lf 1335331) (lf 11543593004) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 138003608412254) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 891787498916200456) (lf 974931) (lf 974931)) (lf 954857684640038923)) (node (node (lf 102815948431523) (lf 1117004865827602484) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1103475377126588436) (lf 6375989319) (lf 6375989319)) (node (lf 2056413) (lf 7305649324896429572116) (lf 2056413) (lf 2056413)) (lf 1026930675263766600)))) (node (node (node (node (lf 1138821) (lf 1117009264881107028) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486564) (lf 136347898544180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1103475377260806166) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 81370840498196) (lf 3195139) (lf 3195139))) (node (node (lf 5167751181) (lf 918844285347528776) (lf 5167751181) (lf 5167751181)) (node (lf 135802505322663) (lf 1026922978078392378) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070927) (lf 1130500274902138922) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 104465953521726) (lf 3408183) (lf 3408183))) (node (node (lf 100615582834835) (lf 954875276826345512) (lf 100615582834835) (lf 100615582834835)) (node (lf 112713432342723) (lf 9150539935839179931724) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030211084363) (lf 16845176912) (lf 61030211084363) (lf 61030211084363)) (lf 3408249)) (node (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490487432) (lf 1103490769484300296) (lf 13490487432) (lf 13490487432)) (node (lf 2056371) (lf 6051225687487578062860) (lf 2056371) (lf 2056371)) (lf 126450682724363))) (node (node (node (lf 1409359877) (lf 126452293746699) (lf 1409359877) (lf 1409359877)) (node (lf 12819243183) (lf 7822320307239519846454) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 1103472078994309146) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 101165405175834) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 126454038773862) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909034) (lf 13691076684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 1130514568956166192) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7453367415764194721854) (lf 3342663) (lf 3342663))) (node (node (lf 828746454143238280) (lf 125352782102568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315497005) (lf 693629116385280008) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 100064014286900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 1130488178260787212) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 828755799320117260) (lf 8523800679) (lf 8523800679)) (lf 918836587893719098))) (node (node (node (lf 73735) (lf 136349643374632) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 1035927978309894198) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 137999044902938) (lf 5973385289) (lf 5973385289)) (node (lf 3391773) (lf 891802893152731172) (lf 3391773) (lf 3391773))) (node (node (lf 1543675923) (lf 112155286732840) (lf 1543675923) (lf 1543675923)) (node (lf 1432179320012849198) (lf 136354743648356) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9003074083391570215076) (lf 1130511271360757822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539285) (lf 130849266532440) (lf 3539285) (lf 3539285))) (node (node (lf 221205) (lf 7527091331768779194412) (lf 221205) (lf 221205)) (node (lf 15503794375) (lf 9150621013826612281444) (lf 15503794375) (lf 15503794375)) (node (lf 16040960177) (lf 828759097586614280) (lf 16040960177) (lf 16040960177)) (lf 109960491499560)) (node (node (lf 57727649128485) (lf 918844280247222324) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062962225558880396) (lf 134699570495500) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905708437688) (lf 675621314945531924) (lf 136905708437688) (lf 136905708437688)) (lf 15436144742))) (node (node (node (lf 684626317392527492) (lf 12215058486) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307680295) (lf 8412616119798322495546) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 1103503965503078436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7453277332776530870314) (lf 3260715) (lf 3260715))) (node (node (lf 3556941843) (lf 12482723880) (lf 3556941843) (lf 3556941843)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1130514570432561222) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211625)) (node (node (lf 11208532131) (lf 8486403088396713525292) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 1103464381204840456) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007667) (lf 74773770665992) (lf 1007667) (lf 1007667)) (lf 1035922479140667399)) (node (node (lf 837764100167843978) (lf 116555346772020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 1103489670777962516) (lf 14966972619) (lf 14966972619)) (node (lf 2105565) (lf 8781397857995132813332) (lf 2105565) (lf 2105565)) (lf 981896878281670732))))) (node (node (node (node (node (lf 155653) (lf 1117004867103031372) (lf 155653) (lf 155653)) (node (lf 11068532859376786292748) (lf 119853881704500) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436448841) (lf 134700107169812) (lf 5436448841) (lf 5436448841)) (node (lf 1941725) (lf 999900282278887444) (lf 1941725) (lf 1941725))) (node (node (lf 1138699) (lf 12483493946) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 918836587021303866) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029675162) (lf 1130496976098770982) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457325) (lf 8191264189316566958122) (lf 3457325) (lf 3457325))) (node (node (lf 83572884127876) (lf 15301640232) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161600707) (lf 1026930673317609544) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 134703462809670) (lf 57731273498697) (lf 57731273498697)) (lf 3441003)) (node (node (lf 12013854883) (lf 8486421102795223040044) (lf 12013854883) (lf 12013854883)) (node (lf 57730333810761) (lf 1130493675550572552) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023669) (lf 6124985642184786214924) (lf 2023669) (lf 2023669)) (lf 94567329153068))) (node (node (node (lf 1335431) (lf 119853881704459) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 101165136936982) (lf 3326211) (lf 3326211))) (node (node (lf 774698310208405636) (lf 981896879154085964) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076626847213796245654) (lf 112163608428616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778321) (lf 1130512369530224682) (lf 778321) (lf 778321)) (node (lf 3506491) (lf 107764488405060) (lf 3506491) (lf 3506491))) (node (node (lf 10671546515) (lf 1026937269984591912) (lf 10671546515) (lf 10671546515)) (node (lf 125908377182403) (lf 1026932872340865100) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609034) (lf 138004682096728) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539321)) (node (node (lf 94569074278532) (lf 9150620983040286703660) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 134699301928968) (lf 58829979607107) (lf 58829979607107)) (node (lf 991349) (lf 7305604284502109274124) (lf 991349) (lf 991349)) (lf 837769595577647158))) (node (node (node (lf 2483200005) (lf 10200973352) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 900819989488533558) (lf 12819226791) (lf 12819226791)) (node (lf 14161600663) (lf 134702523695130) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 918828887084204072) (lf 1433735) (lf 1433735)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930162274341) (lf 138001461477438) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457357) (lf 107759119499332) (lf 3457357) (lf 3457357))) (node (node (lf 6107389979) (lf 8456585256) (lf 6107389979) (lf 6107389979)) (node (lf 8412670172896167501956) (lf 1117009263874359380) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676909) (lf 8191093033839028895752) (lf 15906676909) (lf 15906676909)) (lf 3539327)) (node (node (lf 1035923583015338118) (lf 1116994970222805044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 134702523580428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130743) (lf 891813890684928012) (lf 16712130743) (lf 16712130743)) (lf 1116994971498381370))) (node (node (node (lf 1237127) (lf 954857689203769388) (lf 1237127) (lf 1237127)) (node (lf 12550856883) (lf 112162668904506) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905947) (lf 134702523777060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178789) (lf 792724800862027814) (lf 3178789) (lf 3178789))) (node (node (lf 10134659219) (lf 136347495333928) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309471) (lf 16643981418) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 138001460691006) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 10671579287) (lf 7527109346167288709164) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 1117019159479009382) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753462198448) (lf 101164197216264) (lf 140753462198448) (lf 140753462198448)) (lf 125351036780555)) (node (node (lf 58827831861283) (lf 1117002666804314164) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465227) (lf 1130485979774369812) (lf 5436465227) (lf 5436465227)) (node (lf 1007675) (lf 7305604288900155785236) (lf 1007675) (lf 1007675)) (lf 16644137080)))) (node (node (node (node (lf 286731) (lf 1026937272601968724) (lf 286731) (lf 286731)) (node (lf 103915728511147) (lf 125351439925300) (lf 103915728511147) (lf 103915728511147)) (node (lf 5704933443) (lf 134700107366420) (lf 5704933443) (lf 5704933443)) (node (lf 69826975096895) (lf 8191237155624174780436) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 614411) (lf 13691453516) (lf 614411) (lf 614411)) (node (lf 101717107957911) (lf 954865384040333370) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 1130512369261789222) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 855785096081817648) (lf 3244337) (lf 3244337))) (node (node (lf 116558434312324) (lf 1032232) (lf 116558434312324) (lf 116558434312324)) (node (lf 8338874188302428700867) (lf 1035937873914544200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273269289) (lf 138002265931850) (lf 57731273269289) (lf 57731273269289)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 8412670155297269645356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99135754527527676485861384) (lf 1130496974085505032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219)) (lf 112155286732811))) (node (node (node (lf 1597579) (lf 125351439925259) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623764) (lf 134700241387542) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 6272631660065350516762) (lf 3211529) (lf 3211529))) (node (node (lf 918828891447050372) (lf 1026937273474383956) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416630936) (lf 126457259802696) (lf 12416630936) (lf 12416630936)) (node (lf 6913040483) (lf 138000118513706) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 111063023091786) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 116556688949288) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 9150621000632472748108) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176132714901618730) (lf 138004682096744) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 1116987274044571692) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 137997836943368) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040053) (lf 8781343810401557757964) (lf 2040053) (lf 2040053)) (lf 981884783653765174))) (node (node (node (lf 13221568645) (lf 109961363914792) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879528) (lf 8412670160794827784246) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16577519767) (lf 1130511268944838682) (lf 16577519767) (lf 16577519767)) (node (lf 3211543) (lf 8781397866791225835556) (lf 3211543) (lf 3211543))) (node (node (lf 1695919) (lf 94565113888808) (lf 1695919) (lf 1695919)) (node (lf 9224227824150619963546) (lf 125358956118106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 134703731900490) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 108858631127110) (lf 3244369) (lf 3244369))) (node (node (lf 120409073901723) (lf 900814488306352172) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736542807803314182) (lf 1026940568922259546) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076833871) (lf 828753600028393480) (lf 61030076833871) (lf 61030076833871)) (lf 116558434197588)) (node (node (lf 26940786663461) (lf 14227767348) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124496039062568972) (lf 1130512367516958732) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929)) (lf 13691347020))) (node (node (node (lf 1188972292462395396) (lf 102264782405684) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12550824083) (lf 126456320278586) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844703002650) (lf 1130511269615927332) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227943) (lf 101166210547750) (lf 3227943) (lf 3227943))) (node (node (lf 10403111059) (lf 918834384642424872) (lf 10403111059) (lf 10403111059)) (node (lf 105015844126878) (lf 8486421118188385828936) (lf 105015844126878) (lf 105015844126878)) (node (lf 127008828350631) (lf 1130512371275055172) (lf 127008828350631) (lf 127008828350631)) (lf 3514795)) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852103) (lf 138001997799494) (lf 48933703852103) (lf 48933703852103)) (node (lf 958547) (lf 882780299661443080) (lf 958547) (lf 958547)) (lf 9329164328)) (node (node (lf 90068884532267569981440010) (lf 1026932871938015284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 738671711003901972) (lf 5302214727) (lf 5302214727)) (node (lf 208915397509228) (lf 8781343814799604269076) (lf 208915397509228) (lf 208915397509228)) (lf 918844284475113544)))) (node (node (node (node (lf 548899) (lf 116557293109332) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 126452293746740) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1130493676490096662) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902398014) (lf 999880487445594132) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1663115) (lf 1245290) (lf 1663115) (lf 1663115)) (node (lf 135802102669479) (lf 981886981804605498) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1130525563401519142) (lf 1826911) (lf 1826911)) (node (lf 3473717) (lf 909831590682116158) (lf 3473717) (lf 3473717))) (node (node (lf 152835740327942) (lf 1035937872303685672) (lf 152835740327942) (lf 152835740327942)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500509225) (lf 16442392656) (lf 66527500509225) (lf 66527500509225)) (lf 3424627)) (node (node (lf 29140078370853) (lf 954857687458938924) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514207752328) (lf 1130507969201946632) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603)) (lf 119856096297012))) (node (node (node (lf 7158066364012550996100) (lf 126450951569419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 134700241584150) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 765696604417376282) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 116558434123860) (lf 1187979) (lf 1187979)) (node (lf 16644513944) (lf 116561923440716) (lf 16644513944) (lf 16644513944)) (node (lf 15369789635) (lf 1130534359763107882) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 12348883032) (lf 3211591) (lf 3211591))) (node (node (lf 828746454143238280) (lf 1035953265466703912) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 8412697198885266473044) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742765) (lf 7453115184498247565320) (lf 7315742765) (lf 7315742765)) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 1026920777309929524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 1103464381473275916) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523817079) (lf 738667310608580620) (lf 8523817079) (lf 8523817079)) (lf 12482723851))) (node (node (node (lf 11074183301) (lf 125354526933032) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 135254024700054) (lf 134700509888538) (lf 135254024700054) (lf 135254024700054)) (node (lf 3326231) (lf 855785095276511268) (lf 3326231) (lf 3326231))) (node (node (lf 11879456905) (lf 102258474123304) (lf 11879456905) (lf 11879456905)) (node (lf 12685099180) (lf 14630764634) (lf 12685099180) (lf 12685099180)) (node (lf 1099008066820260036) (lf 16443179096) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 6980042832) (lf 3391829) (lf 3391829))) (node (node (lf 981886983952621706) (lf 94565113954348) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13490512067) (lf 1117012562409242714) (lf 13490512067) (lf 13490512067)) (node (lf 16040911055) (lf 8781397851398063046664) (lf 16040911055) (lf 16040911055)) (lf 94567328481320)) (node (node (lf 57727649128487) (lf 868404) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793800333) (lf 134699570364428) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988130267224) (lf 8781559983183671934988) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 14228217940))) (node (node (node (lf 1188989886728839174) (lf 126454038577204) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11363716796102272647188) (lf 7527172404258653405242) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350171) (lf 134701180911652) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 91266445148198) (lf 3162411) (lf 3162411))) (node (node (lf 14161240211) (lf 100062672109608) (lf 14161240211) (lf 14161240211)) (node (lf 4765294659) (lf 8412670170690432434248) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1130525565414785092) (lf 135805189808295) (lf 135805189808295)) (lf 3359079)) (node (node (lf 2617548835) (lf 136350985551916) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1103458883646619656) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 891787499989942280) (lf 974899) (lf 974899)) (lf 981879282806915083)) (node (node (lf 6862972516324592599178) (lf 112158642372660) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (node (lf 2056381) (lf 738671708118220820) (lf 2056381) (lf 2056381)) (lf 1035937872303685643)))) (node (node (node (node (lf 1204357) (lf 1117009265149542484) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 102266795671606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794259) (lf 1130496975025029142) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 999880488116797460) (lf 3227907) (lf 3227907))) (node (node (lf 9887797121270128132100) (lf 954873082366558280) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 1035930175990972474) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070879) (lf 134702523826218) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 1071961177267748926) (lf 3359035) (lf 3359035))) (node (node (lf 10268893331) (lf 1026932871938015272) (lf 10268893331) (lf 10268893331)) (node (lf 117111478853827) (lf 954875279644983372) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084331) (lf 138004682096720) (lf 61030211084331) (lf 61030211084331)) (lf 3424633)) (node (node (lf 88253503491431971867082756) (lf 1026915280154820652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 6125012663782550487052) (lf 1859795) (lf 1859795)) (lf 7113965579))) (node (node (node (lf 2483101701) (lf 126453166358630) (lf 2483101701) (lf 2483101701)) (node (lf 16040468655) (lf 8043681236124437119030) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 1130493676758532122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 101165405372442) (lf 3326221) (lf 3326221))) (node (node (lf 1302667) (lf 136349643423864) (lf 1302667) (lf 1302667)) (node (lf 11585104751532957909018) (lf 136353133035596) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1035953273856082082) (lf 138000521101360) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 891817186803892286) (lf 3457353) (lf 3457353))) (node (node (lf 101165338640520) (lf 126450951569448) (lf 101165338640520) (lf 101165338640520)) (node (lf 7822338331541218279556) (lf 1026937271729553492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 12482723892) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1103472078054785036) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 7453250294686092181516) (lf 8523800631) (lf 8523800631)) (lf 954865384912748602))) (node (node (node (lf 188423) (lf 10201579560) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 1116992771199942710) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 1130534358689366042) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 90166933454884) (lf 3440925) (lf 3440925))) (node (node (lf 5570207763) (lf 116553870114856) (lf 5570207763) (lf 5570207763)) (node (lf 1432213954964701230) (lf 15301853284) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 1099008066820014244) (lf 1130512370872401982) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3359067)) (node (node (lf 221197) (lf 7822239236948668891180) (lf 221197) (lf 221197)) (node (lf 15503777987) (lf 1035953267077333092) (lf 15503777987) (lf 15503777987)) (node (lf 17248936113) (lf 792708308187611144) (lf 17248936113) (lf 17248936113)) (lf 112159514787880)) (node (node (lf 57727112224777) (lf 954873077803057204) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472097464460) (lf 137998105378828) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056315) (lf 6051225691885624573972) (lf 2056315) (lf 2056315)) (lf 15436177510))) (node (node (node (lf 7379382255801213173892) (lf 918834389742878774) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34638307680279) (lf 900822187169611834) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 1130525563267301412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 855785095679164458) (lf 3309867) (lf 3309867))) (node (node (lf 3556941829) (lf 1116994970222805032) (lf 3556941829) (lf 3556941829)) (node (lf 13624713411) (lf 954873080621727816) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 134703462613062) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3228009)) (node (node (lf 11476967587) (lf 900814490588217388) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1130485978969063432) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 74773770731528) (lf 811091) (lf 811091)) (lf 1035922481624170540)) (node (node (lf 837765199679471754) (lf 1117009263874179124) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 1103490770289606676) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 792714905257377812) (lf 2105533) (lf 2105533)) (lf 1026932871938015243))))) (node (node (node (node (node (lf 286725) (lf 112159515197516) (lf 286725) (lf 286725)) (node (lf 11068532857727317475340) (lf 1117012562409111604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513254010252525640) (lf 134700107235348) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1941693) (lf 101165002719252) (lf 1941693) (lf 1941693))) (node (node (lf 106507) (lf 918836588766134330) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 8412670162993851039802) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029609626) (lf 1130500274633703462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3506477) (lf 909820590197129258) (lf 3506477) (lf 3506477))) (node (node (lf 116558434312338) (lf 15435874344) (lf 116558434312338) (lf 116558434312338)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498665) (lf 138001997692998) (lf 57731273498665) (lf 57731273498665)) (lf 3457387)) (node (node (lf 15235080355) (lf 918828889097732140) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852041) (lf 1103473177297993736) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056437) (lf 6272559594774731063308) (lf 2056437) (lf 2056437)) (lf 102263909990452))) (node (node (node (lf 1597575) (lf 119856096428122) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1103489670912180246) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 855766399552307222) (lf 3350935) (lf 3350935))) (node (node (lf 918813498284261508) (lf 1026932875427872844) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729169) (lf 1130514568553513002) (lf 729169) (lf 729169)) (node (lf 3522875) (lf 108863999836230) (lf 3522875) (lf 3522875))) (node (node (lf 12282159251) (lf 1035944469373550632) (lf 12282159251) (lf 12282159251)) (node (lf 117111747322053) (lf 9150611993433217990732) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133265261609002) (lf 138003608305758) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3187075)) (node (node (lf 125355869642914) (lf 1035922480751755308) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 137997836812296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958565) (lf 7453178237092054122508) (lf 958565) (lf 958565)) (lf 12214255627))) (node (node (node (lf 9463472261) (lf 100065759117352) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 7822338321638029361206) (lf 16040452263) (lf 16040452263)) (node (lf 16577716423) (lf 138001058578458) (lf 16577716423) (lf 16577716423)) (node (lf 3293455) (lf 747687703466000420) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 954857684640038952) (lf 1695879) (lf 1695879)) (node (lf 102816351084699) (lf 14227947604) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280644) (lf 134703329247300) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 107759119564868) (lf 3490125) (lf 3490125))) (node (node (lf 10404369013426299748362) (lf 136347898544168) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1630279) (lf 116556689129556) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 738665112659066888) (lf 15906480301) (lf 15906480301)) (lf 102263909990407)) (node (node (lf 1035927981061849222) (lf 102263037575220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386436) (lf 138001058463756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023655) (lf 909828289194442764) (lf 2023655) (lf 2023655)) (lf 13422878792))) (node (node (node (lf 1368199) (lf 981879286968041516) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 116560715481146) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 101166076616740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195173) (lf 855785095410728998) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 8456142888) (lf 10403094675) (lf 10403094675)) (node (lf 860289795624386718) (lf 1032298) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 1130525565012131902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277151)) (node (node (lf 12819095707) (lf 837764095804915756) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 126452293779558) (lf 48933166964805) (lf 48933166964805)) (node (lf 17181819056) (lf 101164197281800) (lf 17181819056) (lf 17181819056)) (lf 126450682626059)) (node (node (lf 90067113590792198824411146) (lf 109959619084340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1103466581033435156) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 7453178241490100633620) (lf 2056411) (lf 2056411)) (lf 1106046)))) (node (node (node (node (lf 548875) (lf 1035944471588290644) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1117018059967332404) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933395) (lf 1130534358286712852) (lf 5704933395) (lf 5704933395)) (node (lf 69826438225983) (lf 891794097059708948) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1155211) (lf 14228324436) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 8412697184591615311930) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (node (lf 3375413) (lf 101166881767472) (lf 3375413) (lf 3375413))) (node (node (lf 1237015) (lf 918844280247222312) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1117002666804592712) (lf 1613893) (lf 1613893)) (node (lf 66527500738633) (lf 1130525565817438282) (lf 66527500738633) (lf 66527500738633)) (lf 3342703)) (node (node (lf 1351717) (lf 8486457131592242069548) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1130500272620437512) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)) (lf 116557292929076))) (node (node (node (lf 1335443) (lf 125353654567012) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 125356540198966) (lf 7449468971) (lf 7449468971)) (node (lf 12544308434414017740820) (lf 137998776270870) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 6494019610548032061466) (lf 3227913) (lf 3227913))) (node (node (lf 647179) (lf 1035944472729141332) (lf 647179) (lf 647179)) (node (lf 16644513974) (lf 13422641224) (lf 16644513974) (lf 16644513974)) (node (lf 7181475939) (lf 1130525563669954602) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 111063023288394) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 119853881704488) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111478853765) (lf 1117004865827848268) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 125355869642884) (lf 12214255668) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410282221763) (lf 1130534357481406472) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007269) (lf 6272631652368769122316) (lf 2007269) (lf 2007269)) (lf 100064887128118))) (node (node (node (lf 10000375941) (lf 112160387203112) (lf 10000375941) (lf 10000375941)) (node (lf 1369121227842879528) (lf 8486457137089800208438) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 135254830104774) (lf 1130512368456482842) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227927) (lf 7453250307880231714852) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 1116987273641295912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9224218816401005428890) (lf 126458467762266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304034852) (lf 138002266783818) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 108858631192646) (lf 3342673) (lf 3342673))) (node (node (lf 120409073868947) (lf 918828887084269612) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106405347334) (lf 9150612001129799385178) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438324303) (lf 747672310303211528) (lf 69826438324303) (lf 69826438324303)) (lf 116558434230356)) (node (node (lf 22542605918217) (lf 14630469684) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124497688531337228) (lf 1103492968776024076) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13872496543863466164312) (lf 891789699013197836) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 14227767303))) (node (node (node (lf 1188989884648439812) (lf 1245236) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 837769598262853778) (lf 12483117114) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765696389844702937114) (lf 1130512369127571492) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260711) (lf 101166210678822) (lf 3260711) (lf 3260711))) (node (node (lf 12013723795) (lf 954863182198259752) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 918844282260521032) (lf 105015575691422) (lf 105015575691422)) (node (lf 135805726941383) (lf 134703328395332) (lf 135805726941383) (lf 135805726941383)) (lf 3391845)) (node (node (lf 14966841503) (lf 119858310889516) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874311) (lf 138002266234954) (lf 57729796874311) (lf 57729796874311)) (node (lf 1007735) (lf 882780300735184904) (lf 1007735) (lf 1007735)) (lf 918828887084204043)) (node (node (lf 96218878664867) (lf 1035940071326974004) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 1103473178103300116) (lf 6375989323) (lf 6375989323)) (node (lf 2105595) (lf 828752501322055700) (lf 2105595) (lf 2105595)) (lf 954873081225707592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116555346771979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 136347495776308) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1103473178237517846) (lf 14698586323) (lf 14698586323)) (node (lf 2105593) (lf 81370840432660) (lf 2105593) (lf 2105593))) (node (node (lf 1155085) (lf 16644243576) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1026922976736215098) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523604059) (lf 137999850209318) (lf 8523604059) (lf 8523604059)) (node (lf 3506485) (lf 104465953325118) (lf 3506485) (lf 3506485))) (node (node (lf 1252030384766599174) (lf 109958276907048) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 55531042021381) (lf 8486457149184428113996) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282128667113555558440) (lf 138003608223824) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3252619)) (node (node (lf 55528357437477) (lf 981879283881033772) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514207752328) (lf 1103489669972656136) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 8781316788803793485836) (lf 2056419) (lf 2056419)) (lf 125351036878859))) (node (node (node (lf 1089541) (lf 126453166194790) (lf 1089541) (lf 1089541)) (node (lf 11879702699) (lf 12214845494) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364932) (lf 137998776467478) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178765) (lf 765696606027989018) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1026940572009267290) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 125358016593996) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 1130507971886301232) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 130854232637528) (lf 3227975) (lf 3227975))) (node (node (lf 84122707067016) (lf 125351439925288) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693645) (lf 5682263782215928414216) (lf 7315693645) (lf 7315693645)) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 1035927976698888244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 1130485979237498892) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147495) (lf 8191093036038052151308) (lf 8121147495) (lf 8121147495)) (lf 12483387450))) (node (node (node (lf 13221666949) (lf 126454038577192) (lf 13221666949) (lf 13221666949)) (node (lf 97318457409680) (lf 1026920777712959542) (lf 97318457409680) (lf 97318457409680)) (node (lf 135254830006422) (lf 137999044771866) (lf 135254830006422) (lf 135254830006422)) (node (lf 3195163) (lf 101166076330020) (lf 3195163) (lf 3195163))) (node (node (lf 96766755176584) (lf 426024) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 138003608961118) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424597) (lf 130849266532432) (lf 3424597) (lf 3424597))) (node (node (lf 981886983751221386) (lf 1116987273641361452) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13893181639) (lf 119855224012890) (lf 13893181639) (lf 13893181639)) (node (lf 16040911023) (lf 828755799051681800) (lf 16040911023) (lf 16040911023)) (lf 9328558120)) (node (node (lf 57727112241161) (lf 16643981364) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 1103503963892465676) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140754200477940) (lf 76972793921548) (lf 140754200477940) (lf 140754200477940)) (lf 15301927012))) (node (node (node (lf 110511187370117) (lf 136349643374644) (lf 110511187370117) (lf 110511187370117)) (node (lf 1387172460461588500) (lf 7822320309438543102010) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 121510733439179) (lf 137999715794980) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195179) (lf 999890383721447462) (lf 3195179) (lf 3195179))) (node (node (lf 7748434236364146507923) (lf 1116992771199516712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5033730115) (lf 8486457146985404858440) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 134703328591940) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457383)) (node (node (lf 2885984291) (lf 7527172396562072010796) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007715) (lf 909801898499457032) (lf 1007715) (lf 1007715)) (lf 1026915279751708683)) (node (node (lf 783720904639398026) (lf 1026937269984591924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1103486372243030036) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 8191093040436098662420) (lf 2105589) (lf 2105589)) (lf 109960223342664)))) (node (node (node (node (lf 1335429) (lf 1026940571136852058) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 7527109351664846848054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 1130500273559961622) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 1071938082557460500) (lf 3252619) (lf 3252619))) (node (node (lf 112709673787525) (lf 1035937875659374664) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010591510958326464662) (lf 1116994970223198266) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610177917086) (lf 138001058709546) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391803) (lf 891820490707484740) (lf 3391803) (lf 3391803))) (node (node (lf 100615985504407) (lf 1035940071326973992) (lf 100615985504407) (lf 100615985504407)) (node (lf 125907571876035) (lf 9150566957436944203852) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 134705073340504) (lf 59930564976683) (lf 59930564976683)) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 9150611975841031946284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 1130514566271811592) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859763) (lf 6272586616372495335436) (lf 1859763) (lf 1859763)) (lf 9329000500))) (node (node (node (lf 4630585349) (lf 136348770959466) (lf 4630585349) (lf 4630585349)) (node (lf 11745452199) (lf 8412616117599299239990) (lf 11745452199) (lf 11745452199)) (node (lf 1098999269653250196) (lf 1130494776270176282) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162383) (lf 891797395594592282) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 94561490010152) (lf 1433739) (lf 1433739)) (node (lf 11585104749883086422042) (lf 13691240524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 1130525564072607792) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 104460584681534) (lf 3195211) (lf 3195211))) (node (node (lf 101165338624136) (lf 1117019159478976552) (lf 101165338624136) (lf 101165338624136)) (node (lf 8412634141899923931268) (lf 1035944469642133588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941709) (lf 6493992579054663139336) (lf 1941709) (lf 1941709)) (lf 3441023)) (node (node (lf 127005875298467) (lf 900822184887795764) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798647) (lf 7453277316283856453644) (lf 7986798647) (lf 7986798647)) (lf 981886982677020730))) (node (node (node (lf 319495) (lf 94568200962092) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 100064014712886) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 1130494776941264932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3473693) (lf 999889284209819684) (lf 3473693) (lf 3473693))) (node (node (lf 1812127763) (lf 119852807651368) (lf 1812127763) (lf 1812127763)) (node (lf 1432213954964668462) (lf 15435907174) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 1892455) (lf 1130514569895690302) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 1812111373) (lf 8412535047308448284716) (lf 1812111373) (lf 1812111373)) (node (lf 15503843527) (lf 1117018059967381604) (lf 15503843527) (lf 15503843527)) (node (lf 17181819116) (lf 855785093397463048) (lf 17181819116) (lf 17181819116)) (lf 116557292929064)) (node (node (lf 57727649128457) (lf 1026930672914726964) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 1103512759985618956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1040507) (lf 6272586620770541846548) (lf 1040507) (lf 1040507)) (lf 1106026))) (node (node (node (lf 900799099506311300) (lf 954863186761908278) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 34638307581975) (lf 7822338323837052616762) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 134701181108260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326251) (lf 101166479114282) (lf 3326251) (lf 3326251))) (node (node (lf 5704687637) (lf 13422362664) (lf 5704687637) (lf 5704687637)) (node (lf 14161584323) (lf 8412697192288196706376) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 138001997496390) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342697)) (node (node (lf 12013838499) (lf 900814491930394668) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 1103466580228128776) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 999873891047030792) (lf 811059) (lf 811059)) (lf 94565113888779)) (node (node (lf 1417261) (lf 116556688949300) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1130512368053829652) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 855785094202769428) (lf 2007277) (lf 2007277)) (lf 1035940071326973963))))) (node (node (node (node (node (lf 548869) (lf 981901276328181844) (lf 548869) (lf 548869)) (node (lf 11068532859376786243596) (lf 119855223881780) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1103503964429336596) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 1071957876316946452) (lf 1810621) (lf 1810621))) (node (node (lf 221195) (lf 954865385785163834) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 954865382698156090) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 134702523793446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522861) (lf 93465468338218) (lf 3522861) (lf 3522861))) (node (node (lf 954846693886673028) (lf 868392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161633475) (lf 1035937872572366920) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1130534361642156102) (lf 66527500755017) (lf 66527500755017)) (lf 3506539)) (node (node (lf 12013887651) (lf 9150503889449974857772) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007267) (lf 828743704692031500) (lf 2007267) (lf 2007267)) (lf 1105972))) (node (node (node (lf 1204363) (lf 119855828156506) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 1130512368188047382) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 82470352060438) (lf 3383707) (lf 3383707))) (node (node (lf 7527046280383705464964) (lf 1035940074682630220) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653868811560468630) (lf 119860189937736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520355442768) (lf 138000118448170) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244351) (lf 108864000032838) (lf 3244351) (lf 3244351))) (node (node (lf 12282224791) (lf 116555346772008) (lf 12282224791) (lf 12282224791)) (node (lf 125907840344261) (lf 1026932873683042380) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261412394) (lf 1130534363252768862) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3219847)) (node (node (lf 1026915284114751620) (lf 1116987273641803820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 693631313797922828) (lf 958549) (lf 958549)) (lf 12214951990))) (node (node (node (lf 10000343173) (lf 102264782405672) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 8412634131997808754742) (lf 16040583343) (lf 16040583343)) (node (lf 14966907031) (lf 1130507970409906202) (lf 14966907031) (lf 14966907031)) (node (lf 3326223) (lf 8191102056431446442020) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 1026915279751708712) (lf 1433759) (lf 1433759)) (node (lf 9224227824150620029098) (lf 136353669906516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 134703463465030) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539277) (lf 909835983359918150) (lf 3539277) (lf 3539277))) (node (node (lf 102815008776339) (lf 819749693805723692) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027628456416746422278) (lf 1117009264277127252) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999)) (lf 10201686068)) (node (node (lf 1035927981531652230) (lf 13422362676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12248998395249496195084) (lf 1130507969470382092) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577781943) (lf 101164465651724) (lf 16577781943) (lf 16577781943)) (lf 13422911560))) (node (node (node (lf 1630343) (lf 1026915283241828396) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1130507971080994852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227941) (lf 909828290939273254) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 12214255656) (lf 12013707411) (lf 12013707411)) (node (lf 105015844192430) (lf 16644030584) (lf 105015844192430) (lf 105015844192430)) (node (lf 131407143526599) (lf 138001460822078) (lf 131407143526599) (lf 131407143526599)) (lf 3318163)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 57729259987013) (lf 136347898544234) (lf 57729259987013) (lf 57729259987013)) (node (lf 17181802672) (lf 101164197412872) (lf 17181802672) (lf 17181802672)) (lf 9329000488)) (node (node (lf 90068884478223274941366282) (lf 954875276826345524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1130488178797658132) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 693635711844433940) (lf 2056379) (lf 2056379)) (lf 1032203)))) (node (node (node (node (lf 286739) (lf 1035944469373550603) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 125352782102580) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 1130488178931875862) (lf 6107586627) (lf 6107586627)) (node (lf 14093884496544902529118) (lf 8781541973183208931348) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269899) (lf 14630977626) (lf 1269899) (lf 1269899)) (node (lf 105015777091735) (lf 981886980462428218) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804045) (lf 137999850012710) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 882809992917844030) (lf 3391797) (lf 3391797))) (node (node (lf 1252030384766599174) (lf 954873077803057192) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 55530505183301) (lf 109959619362888) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 138002266128458) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)) (node (node (lf 29140078338083) (lf 954857686116761644) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490503876) (lf 134702523547656) (lf 13490503876) (lf 13490503876)) (node (lf 2023651) (lf 666609716033650700) (lf 2023651) (lf 2023651)) (lf 116553870114827))) (node (node (node (lf 1597587) (lf 1117018061242564708) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 126456051843126) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486509076) (lf 134700241453078) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 7231889373497756303386) (lf 3260681) (lf 3260681))) (node (node (lf 647215) (lf 116558433960020) (lf 647215) (lf 647215)) (node (lf 136351858475160) (lf 136352864600136) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 134701583761450) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 12348883024) (lf 3195205) (lf 3195205))) (node (node (lf 101715094462601) (lf 1117012562409111592) (lf 101715094462601) (lf 101715094462601)) (node (lf 125907571875973) (lf 112158642618444) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742821) (lf 5682227753418909384712) (lf 7315742821) (lf 7315742821)) (lf 3441021)) (node (node (lf 1368103) (lf 900819985864507444) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 1103463281961631756) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 828752500785184780) (lf 2007253) (lf 2007253)) (lf 1116992772475125814))) (node (node (node (lf 11074117765) (lf 116558433779752) (lf 11074117765) (lf 11074117765)) (node (lf 167129056133160) (lf 9150539923744552026166) (lf 167129056133160) (lf 167129056133160)) (node (lf 122059885166742) (lf 1130514567479771162) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277079) (lf 828759099465662500) (lf 3277079) (lf 3277079))) (node (node (lf 9731940489) (lf 94566456066088) (lf 9731940489) (lf 9731940489)) (node (lf 9224227823600260169882) (lf 14630600794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 125909316706469) (lf 16443179088) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342675) (lf 111057654382666) (lf 3342675) (lf 3342675))) (node (node (lf 837756402512576650) (lf 954857684640104492) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12027736546106338197510) (lf 1026940570264436826) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 8191102041038283653128) (lf 69826438324271) (lf 69826438324271)) (lf 10201686122)) (node (node (lf 57727112241189) (lf 15301640244) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 1130514566540247052) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 909804096448970764) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 14228185172))) (node (node (node (lf 9740205152082650513412) (lf 119856968712244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460461703204) (lf 136351925076026) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696388194831515674) (lf 1103492970386636836) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 1026920777309929512) (lf 14161207443) (lf 14161207443)) (node (lf 860289795624386718) (lf 9150503904843137646664) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805726941351) (lf 138001863278660) (lf 135805726941351) (lf 135805726941351)) (lf 3424613)) (node (node (lf 999903581552459926) (lf 125355869110316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453641) (lf 16845283408) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 891787498379329544) (lf 974947) (lf 974947)) (lf 918828891312324652)) (node (node (lf 102816082665643) (lf 112157300195380) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 2056429) (lf 7231862348601457147924) (lf 2056429) (lf 2056429)) (lf 981894679258415176)))) (node (node (node (node (lf 1106053) (lf 116557561544788) (lf 1106053) (lf 1106053)) (node (lf 6936768500368374268044) (lf 8456585268) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 1071938082557263892) (lf 3187075) (lf 3187075))) (node (node (lf 5167489029) (lf 1245310) (lf 5167489029) (lf 5167489029)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 1576329145188302926) (lf 1130534359494672422) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3522869) (lf 104465953390654) (lf 3522869) (lf 3522869))) (node (node (lf 87421443301523) (lf 1117002666804314152) (lf 87421443301523) (lf 87421443301523)) (node (lf 97926681079912863791333380) (lf 954875278302806092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757233557544) (lf 16442523728) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375481)) (node (node (lf 55528894308389) (lf 9150566939844758159404) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490503816) (lf 1130511267736879112) (lf 13490503816) (lf 13490503816)) (node (lf 2056403) (lf 675616916899020812) (lf 2056403) (lf 2056403)) (lf 125353654517812))) (node (node (node (lf 872488965) (lf 1117019159478976523) (lf 872488965) (lf 872488965)) (node (lf 11879702695) (lf 7527172402059630149686) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364884) (lf 1130534358420930582) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 855785094605422618) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 1117019161626607718) (lf 1433745) (lf 1433745)) (node (lf 34638576050203) (lf 126457528238156) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 1130512369932877872) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 130854232637544) (lf 3260743) (lf 3260743))) (node (node (lf 101165338640532) (lf 1117018059967332392) (lf 101165338640532) (lf 101165338640532)) (node (lf 125908377182341) (lf 1026937270387376212) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693613) (lf 6272586614173472079880) (lf 7315693613) (lf 7315693613)) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 1116992771199516724) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 1103466580496564236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447)) (lf 900822189384204346))) (node (node (node (lf 13221798021) (lf 10201415720) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 1026920779055136822) (lf 1466419) (lf 1466419)) (node (lf 1108007568218308758) (lf 1130525562596212762) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3375389) (lf 101166076461092) (lf 3375389) (lf 3375389))) (node (node (lf 1204243) (lf 109955995041832) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 15301689444) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 16443179112) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490133) (lf 122052770775128) (lf 3490133) (lf 3490133))) (node (node (lf 8043618172539877081226) (lf 94566456131628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127007486189767) (lf 1117012562812010586) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407076245678) (lf 7453250292487068925960) (lf 131407076245678) (lf 131407076245678)) (lf 1138728)) (node (node (lf 26940786647049) (lf 1032244) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 1130525561656688652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058410315284664) (lf 675621313871790100) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 15301959780))) (node (node (node (lf 110511187435657) (lf 10201579572) (lf 110511187435657) (lf 110511187435657)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 134701180977188) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244331) (lf 1071947978162110502) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 100064014286888) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 954873079279550536) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 1130534361507938372) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178857)) (node (node (lf 2886000675) (lf 7822320301741961707564) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 1103463281693196296) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007699) (lf 74772696924168) (lf 1007699) (lf 1007699)) (lf 1026915282369413164)) (node (node (lf 837765199746654346) (lf 1035944469373550644) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13893198023) (lf 1130507970007253012) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 8781388850795878055956) (lf 2105581) (lf 2105581)) (lf 954875280248963148)))) (node (node (node (node (lf 1597573) (lf 1035947767908483083) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 8043618185729653817398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728659) (lf 134702523662358) (lf 1728659) (lf 1728659)) (node (lf 3293443) (lf 693636812966674454) (lf 3293443) (lf 3293443))) (node (node (lf 112711552868493) (lf 1117002668952191048) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 102263037968442) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376071249) (lf 1130507971483648042) (lf 6376071249) (lf 6376071249)) (node (lf 3440955) (lf 909834889216999492) (lf 3440955) (lf 3440955))) (node (node (lf 10671562903) (lf 112157300195368) (lf 10671562903) (lf 10671562903)) (node (lf 117111747289283) (lf 981896877409255500) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 138003608223832) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)) (node (node (lf 125905692565667) (lf 1026915281496997932) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 134699301863432) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 828747003226963980) (lf 1728691) (lf 1728691)) (lf 136348502523956))) (node (node (node (lf 2483134469) (lf 9060728938) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 8486403093894271664182) (lf 12819226795) (lf 12819226795)) (node (lf 14967005383) (lf 1130496975293464602) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 84669375381530) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 819749693805658152) (lf 1695883) (lf 1695883)) (node (lf 103916399648923) (lf 119860995244116) (lf 103916399648923) (lf 103916399648923)) (node (lf 59930430971941) (lf 1130534360165761072) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391821) (lf 107758045757508) (lf 3391821) (lf 3391821))) (node (node (lf 1269787) (lf 126452293746728) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 9150621005030519259220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941677) (lf 828752500516749320) (lf 1941677) (lf 1941677)) (lf 3473791)) (node (node (lf 127005875364007) (lf 1026922976333217844) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1130496974353940492) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 855785093665898508) (lf 16712130791) (lf 16712130791)) (lf 1035930178205564986))) (node (node (node (lf 581639) (lf 900814493675225132) (lf 581639) (lf 581639)) (node (lf 3557187603) (lf 1116992771602710582) (lf 3557187603) (lf 3557187603)) (node (lf 8120901705) (lf 1130496975964553252) (lf 8120901705) (lf 8120901705)) (node (lf 3490077) (lf 1071946878650482724) (lf 3490077) (lf 3490077))) (node (node (lf 3422773267) (lf 125351036878888) (lf 3422773267) (lf 3422773267)) (node (lf 11732696719070832541742) (lf 136354877866086) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 61029942616103) (lf 138001460625470) (lf 61029942616103) (lf 61029942616103)) (lf 3440987)) (node (node (lf 172045) (lf 819749697295401004) (lf 172045) (lf 172045)) (node (lf 8486430125394151096454) (lf 125352782151780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140753462198448) (lf 882806691161735176) (lf 140753462198448) (lf 140753462198448)) (lf 116557561364520)) (node (node (lf 1400875) (lf 1035937872303685684) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1130534357749841932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007723) (lf 828747003763834900) (lf 1007723) (lf 1007723)) (lf 1138794))) (node (node (node (lf 900803497552822404) (lf 1026920780799967286) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 65425170161703) (lf 918836585679126586) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 137999715991588) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375405) (lf 891806191687614506) (lf 3375405) (lf 3375405))) (node (node (lf 117108257235091) (lf 14227767336) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235326147) (lf 8486484168583169130568) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 134703462678598) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359083)) (node (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 1130488177992351752) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 1071931485487693832) (lf 679987) (lf 679987)) (lf 94567328989228)) (node (node (lf 59926672416811) (lf 1026940568519524404) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 1103492969312894996) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 101165002522644) (lf 2007261) (lf 2007261)) (lf 112157300195339))))))
set_option maxRecDepth 524288 in
private def p32856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3401b822b00da18a439286490ce6043c00781e6a07b0e2462c503b8be203dc2c28597086e274c07e8ac49f3f023406882131f3d40e60ea8c58915f060411e81fa8cf703f4457461f8cf60054373861ea06f08dc0e050358b9e40ce2f587190e5a1caa818c58d0b2e11327e9c0b501823f4a34dd0290d353be611b8f728d371a6c174902f188e17942f387c102a604342cb81671df11a6e34d8a309f4316cc2e74f799f4219da36ec72d0db91a6e34d8f790bb640c434c4f7984c216ec2ed8285021a3de47a8873b20631cb434e901a8d37098450b85a9120e176c15d869b0e721a342c285950bde285c137818d032e13545af4f7989263de238dc71d0e3540be62381ad18451b4e39686d2a05b16a412d8270a05707ec64f50298bce29b451882d715c9409e12d826ea04b33741f78ce8a047059417741ad82c606b2810c08f203b17942f3901ca03f023c2f285e700722fdc80ec0e502a9406e13082d705751cde39c87371e9d406661f851f189d3bde77b8b7ea02f100424e4ff787e20fb47fb501589e2115a809c5e702d20a3c1775011819e3f1a807c17903453e0e05a80bb1f052ec68078bb102b22ee2807c15f02b62f9a7a5c5a91e9540362f6900b8bde159a803d007048e179c175816d02d23de2804c06302d20a3c0944f4b84b63d2a7d3c1e701623e9c33a500784923bba802c0cf00f1400e2f28ca51e5a328a800c12f00f13ffe38a862c9ffb17945ce8f2d17353fee02d81109ff317941f783f31fef32347968c8a9fa3016c7e84f4b84de3d2c15d4ff58e721a6a7f9c0c905dd3fc62f28f2d19f93fbe2d4826f1eaa173a777c5ef0bda157a388cc8d09c633e231bc7270c6d189e2f28c3d189e138c7968c4c8b0316042f58eef0e21184e31386129fdb168c3138f4e9fd71c9c33a4fe98c7a1c9431a4fe780a2029a7e3c08d1f8d3f3e1f783f319f1189635c80b10c4a191a30ec6410161185e058863d0c82185c30e86290d6a3f3c0374fe581620d243208fe38e2a1ad27f0c05d00be322a7efc17103f53f760bb81b49fb70bdc1a74fd9805a07ea65bc5e507de0fcc65c8f2d196d06b604781ac9faf3cb46804fd5989a3cb4627400380d6000c0874fd3808e01e27e8c0b10c82187432681149f9f001c1a44fcd810e022461f4fcb811a3e0a7e4c7250c913f1e02280a29f8b016c01d8f8580d602c47c286289f87090c032828d038131ae6358b8306d231b27e0c5e7051a0b9a7dfc23f05d53e5e7cb86689f7b090c1514fbb8c2e19240884fb98e4a19a27dbc06100f13ed62f382ea9f67179c7b64fb184423ebe0bd81fa9f5b1c943584fab87ca017c7d4c0b10c82187435a83469f4f1c9c31f4fa584720baa606cc0d02b602345ef4f7d8b321634031806505463df27d1c0b10c823e8630e864d02213e7e02780a29f3b193c385866c9f37043c0358f998c923e5e39286289e1b024c7864f959e5a115a7c9c04500f13e2639d87018e5a1c02310c66f0162188432241ad8bce17947c441a5834a00740d64f918bce0a3c1734f8f8bce17947c6c08f02a53e2e0bb81b29f1303ac0ab4f87849602c43448f858e4a18f2606c15902b630345ef8f83809a028a7c0c5e507e20fb47bfcd071e5a34427bec5e70182030c1774f7b9ee632027bcc5971df13dde05a80b705dd3dd603282431ee705e40e04f6f80c23dba03fc06100fd3dc6032824302f2070a7b7c5e700fa3db605a80b705d53b9677285cc9ed7007c01881a29ed316e430886278e6e189c394c7290bd53b9e2d98ee69ecf165c2c6835f07fa11427b2c5ef0bda15727b1c28f08a10ba62f382e785d2031c1734f618b5e0c9424784349e973d2c34d4f5f8b5e175a7aec183030a16827adc12105453d6618683de9eaf16d428385cc9e9f16cc7a74f558e321a3e396868e8bab16ac30a85d49ea73c3c0194f518b76184a7a7c5dd0c253d3639b8f4b8e721a32788c2710d2317ac78886908ba3168c2e847138e26160236ac71d0da91b6e36d87390cad3d2602981a69e8f1b8c37586a28da31b447a2c7390db53d0e2d585d49e83179c16482cb04d207d279fc71d0d213cf6016802f09753cee11e81f49e7316b4269860308693cde00d802f06753cd60be817b1e453cce1648f231e6302440bd823f03e93cbe03080d300f13bee1808efa9e5b024c1fb8301076d3cae07181029adf246458c850f16250dc61b88d7706da35c21b8cd731af20dc46b74f29820600b40d44f27849a3c9633487250d110b362f382d105993c8e2f382cc9e4302d405c849c9e3f17042ec4d7387060dac6b94f1d80ce17141af4f1b82223c6635b8f178e16193a78ac0bf018a00ca266c5a5099a3c4e2f586ef1e231c743974f0f82fa05fc2d0444f8b8a113c03383f706bd3c361fc83b69e1717042ea4f098aba159c11d8f0788020332782c58f0b361142781c5bf0bb13c064b982d114dd3bfe03080d300f93bf635887250d913bee04983f7075d3be62c6845088ab11542c8844e9def2e742328ba69deb110409b4ef38bc20e7c29884691de317ac36d8eef8e721ca2776c5a30b9e131c38c86ed8e5a1bb2775c5eb0d061c3c3984ee98bc20e7c2374ee78b9e1844772c7171dc71ce439b40f381e60542770c59b0b2213ec27a824503813b7e2d1851308be174a76ec5a30b6e174276dc417083200ca2e6c5a30b99) (ReplayFast.packedGroup 6 0x190c336867917821e9401b81cd00d52f9e0e882251f3519e602c904f0c9e1c2c33686490e4a18a406480c70cf22f9c7cd806b0462001401d869d036f06dc26e855697cf07340ea9072977f056c5df469d9966415c640467980b2413c327870b0cf219b43218087019202d40638177045202c40dd84dd04aa155c0fe81e703ca41a42a582b702da33a21a5c0c700b20d2c043904f0c92193c392870b0c52190c336869d03a207340ea87a5207e31fa3d2c0c9018e31840bb8229016206ec65b84dd0aae32fa34ec0c9018e01647cd806b044a08a41188005007631840db906109ba155c659434b8372031c1a58f9b044a08a46209061187d0d2e0dc80c703a207340e4d041188106e606380bb0bca179c0b381b90392317c64941c982ce06b406480c720b20d2c34e81c907ea0f9c1f88f810d63155c2788cfc8d3b17942c685970112022c7ca8ca4839341640b38165035a01640e48c9f0d621a7405846b1a0b20324063858d0b2e08cc5f38cb2839307247ef81650192031c06080bb00b217942f38155005a00bc06b83b7021e193c38586430d6e02c4115822d0386337467484dd09e23f6c66d469d83923f7c02c86410e2a1934089434ba0b207247ef816702ca01646728cad011208ac1a580b10c821c54326869c8697059c06480bb0bca179c7fb87a51a1907267ef81b902ce059406480c7018202ec02c85e504ee2fdc6498ce520b232b4044822b20e231ec01d8c6b1f8a01ac31487250d623fdc6868f2d076e340401882f105f6072467984dd06d20d2a7fbc0c9018e0fac1f78d011a4e3dce278855698d72fdc0b382770372324c8388c7b03b634925fbc1b9018e02ec2f285e717ee317e62f901d1905317e0dc8c6b18be05946448059011208ac058863d0e4a18a464a806d070e323a635c03920422fba62fc5e51fed2fde06480c7017617942f38bf707da0fd41f88f810aae13c43d28cf897ef3f7c63586b70e16193c5fb8c5f007631ac35887250c52416402c8f7320f201aa7bdc23319653dce63586b50e2a190402c8f7298bf31ac35a87150c8209dc0b2805920e2317c6338f73811208ac0584c6b84ee031c0608f7b20fa3dcc06480bb00b201a42f28c711e5a0edc63682f105f631ac1a34c5fa0b241c462f507d9ef6416413b8fdf02ca032406380c1017617940e08031076e3374652808904563f140ed8d0e9ef7416413b8fdf027e40540b2808b1ef6147c64f823320e241ee62f8fc520f3076c6585071818e03047b94f7b84ee031c060805920e241e483d84dd1fb63dec2788f7318d93dee13b80c701823dea83dc0c9018e03040e4855702f2320283cc08b20b23f7c0b280c9018e41ec2ab808b20b2016426e8fdb09e2336c83c8ca2a0f733a4659907984563f12838c0c7018201640e081c702f213747ed906f1902076c695506f89e231b40ed8d04a0db0da41a4501f89ba070a7efc1ad02ce315661884a318591e961db802f02a906e60d680bb0bca179c0dc87a520de41c45da47b3818e02ec2f38f8b03663f7c60d47a5835a05940dc8c23045e1ecc2cc858d035e0a9c02c8c1d03a21e9483641b983721ecc09f901502ce0324063805918aa07440e6907918c131563d98c55045e3e6e02c80030dce19bc0d9800f000a3e6a0dcc7b302ce031c05d80590bce41ec62a822f0372000c373866f1f1606cc318cfdf1959000e02c86310ca2000a0dcd07b18aa08bc3d980c9018e016480f870b0c8619b40d981b900161374058855720ef0fd47c0501f8f6641da62ac7b302ca016480f8c5500d541ee06381cd03aa1ecc09f901502ce032402c907320f341a438590778c9e0164089507398fe411e82b8cb08d3b02ec02c85e50bce1a7408747b382ca1ecc13e904703aa339a3d9c165035a01642f38c23045e41cc83581d120da1ecc16b87e6a0db06b40b38c3120da41d6058863d0e4a1a241275073835a41bc5da80bb0bca179c838c155035a03940af8be2a0df06b40b38c3120da0594611822f00b2031c83780b10c7a1c94314902117c600e403581cd1f3e304a837c089010a306c8308bb4a0db17941f683f118523cb4613504782ca016413e901f00d618a4392864917ed407682381fa97ef059402c901d17ee0364088501d81764072835ccb504fa3072834c22902ee0224321866d016206ec26e854b0aae3e046934c618bce318464c8faf81223eba833c23b0aad415e0bd9056a0cb05ec10e50638d561ae2830c08d0bce08340fb4fe99fd202c282fc04f041e41760bd81a2a0b708ec2ae5059812222ba82bc5e7012208240fc4fc382f23f0a82ac15b1779414e0ad8bb4a0a33ffc31c504f81ba043a826c2b703c941262f39048a097019477c504982ca3e92823c02d02a940f604481e49f43168c7d04153811e17942f3823704aa02d40a9503b846a07ea457c5e7115d40563398069112606b4810813497cf40542ab469d81ae055234dc72d0d3919ce806903b17ce1a6c2cc858d0ce6018402380d300f204c40959047054119ce3398b7e8c771aac31d4c558c521c9432481128ce7315481e8672a08f16342f3859704720bac0b4816d08a119ce3398c58a08b014c0815043806e00ec5dc9041987640fe068821304a919ce02c903b17ce1a6c13b890703b607546228c3b187a014c0bc8291051a068c6078c4703fa084c1048bb9187e)) (q (ReplayFast.packedGroup 6 0x3f34063855709ba093c1ba82d5201a0304249816f0946329c115861703b631d466882911df1191e2f286cb0d9a1c5435586b50c8e0d2405882f105ee08ac1db8ca48c93128c628424f800606e41278c471f823112127c0c9018e155c26e824f19ce34640b4836f0cc630d2127c3750192031c2ab84dd00b219e4249816d049e03743248f1b0691192600386488cf3000c33c8ce51f82335233cc3750192031c2ab84dd04fe05a433c866381ba198a33cc003037205bc7e08c208cc701640888f19069918c611582b70022004c0a283a303d5185e02c86168a9718941a643f59e5a34321f6cfcf1a0e0fac688424f99ca05ac61140038006093c33c40038006032406383f50aae137412781b900b20fb462b80870c62152c06480c70aae17942ca858d09f6345479683e31a1918c61f6824f1455152e05886410e2a19ac06380bb0bce0b647ee863087db000c06480c707ea155c26e81b9017601642f285e70a96198c1f6866f03f600c40b883b705b2022c627466f9f9a30fc0bb82d887db17941f683f11fa9198e043854b0006032406383f50aae137405d80590bca16542c685e709f60d14796866302e200140bb81fb20060fb47c2466385b20f9c328c3ed1a15152e0ea84a31a31000e063854b02d2000c328822f044a08a48178c9f0dce32d2328c0c70a9605a40dc8c3d191208ac1138c83190a418482a43f58a9605a41fa86278c4e08c41198c888c4f325c1178ce887eb152c0b4824f0372031c05d80590bce0fd464b8c5b19d2349c7c08087016218f439286290cc6189c65981fb03ee05c40bd81fd1902073401d82d900de06742818d2a8c4f06e462d808700b23e04058863f0e4e19d405a82b702ee07940fe8c0c87eb152c0b4824f037217941fa8c9319ca315c3138cad056e19441f783f30cd33f5c68646518c4e32b40bb81b918ae021c06480bb00b21794058863f0c821c9c38a86750d6a07ac28f8d0d1e5a0edc68082f105f6138c8368cf28c4f06e462b80870192031c06080bb00b217942f381fb006205c40bd83b718f634340e6803b07de0b6405884dd09c618f468087250ca10fd62a5816900b217941fa86270cd21ecc04380b10c821c5435a866f16d23224646860d17812da60638b6903a207346304bc188ca2b4a5b4c3f500b2021c058863d0e4a1a240b48b69018e02ec2f38c9f196a07dc0fe824c96d3183404383f50bca2b4c5e0846519711ece2a5816907ea06e461e8c47188218340e887e7178119a631383f5037202243348c3d188207445e0462787ea06e406480bb00b217943d99015187a2da47e68c3f203202c428f8f2d076e19043138c4d05e20bec38a8c4b0d6a41b25b4c1b90192031c06080bb00b2179c0fd906120ae00c40b88bb91876021401b81cd01620b6431e84dd09c61c9462686518c5219423d9c3f500b2021c05886410e2a1ad4334866f0c861c2c372854b02d2031c3d9860d092e1194652906102b62f3a3d9c0c7193e1b9e830815b178d19be06480c7017601642f285e707360edc01882f105f607ec6508c832006138c83646698a9605a41fa8059010e02c4321870b0d5209fc30682b705b509fe2518cde84f309fc13c85808c8b147c547454b8006093c62a42d98c4206d2127c00302d6305c12781d51869093e001816b182e0b640dc8c0f010e05b4611822f0b32163415380c9018e01642f2824f036a13742a58557183a30dc2718c271e5a30a41f780b10c7e1c9c33a87b318360adc28f81ea8a970b640dc8c0f010e308c02c902916d230dc2a58bc085b3031c05d85e702e205dc0fd8c1a849f0164001816b02da308c0dc8c0f182e0b6411786690e4a1a24322824f20d519160b580030372303c0438c1702da308c11780590cde1b9c32280b10cd61c5435386770192031c2f285950b1a1ecc60d8177056e0b6c0f5854d186e155c27d8c2d1e5a0f8c61447b3837205ac60780c720c2414a16cc087045e032406380bb0bca179c3d9866f0cd61b9c38a86450d4e02c416c82b7183607ec01883b718520f8c6164bc18462016483a4b69844a0324063855709ba06d4792824e8ca30d7c1b0806e822b19bc3738651022928ae0ea8d248f4b05dc15b868b83fa0792125c5e50bce28ac56982d714cd000e125800302da19e664984a3191d19b606e81108007000c13b82e884f701640e6803b00d5092e125827b0005092e13d81b9018e016461e8c89209e19e43268bbd02b21c545f786a71f06092c641822b05030adc16c427b821a06e40b78493018e01643368c3d1912021c06e828104f619e45de815917de3e0c0fe824b190608ac15b868b1f3e31740ba8f7903c91a2e0dc8c3d1912320c15b822b03fa021c5b480590bce32144dd82710d2e1ab43a1868b03ba3252345c5e714e2176c7c38ff90c1d092e0fe805920c2083c6428c5d044e075c01d824b00d63ffc34546798372056c61e466d837209f46238087021a02d405d8059036e337c3248035006e00ec01e8bc718ce336405180a51f3e07f41e7906b19ba074411283e31f0d19260dc8c4701ba01640368fbb0c510d2e06380bb0bce05c40bb902a836f337c1c28ce2800706e45f3834b1882000c61d9057187e08a481c8f9a800706e406480c700b207340b98f9b000608c43738c5b0cde06da1a5cbe706960164043904f0c92193c392870b0c52) (ReplayFast.packedGroup 6 0x324c5418d248cdb01642a6c36f0691118e0dc8087000601642f38091115e07dc0fd8c9303fa008c0bd80cd18f6094c0e68cbd044a3e1a0f4c1b91a1a34540f48ce5049f179c00182ea849b09dc68683e3010e016435a86b70e2a1c2c320864f016208a46498297209e185a0f4c1b907fe34041b780b9017e0f8c0a1808700b20504656822b016218f431f87250e4e1b2433a840507720e7c1dd83bd03d233cc5eb81fd1fcd050602c85e7115e07ec649817b045e050463d41b98a9a091c11180cb017a11942f281b916d2337466f83b705e2093a0dcc54d048a08ec11180cb017a118c2328143010e01642f281b9049a3cb41d983b707720bc417d866d191e32ec67e8cef03a20fc401e836900e701cc058466d810e01641f3824f016233ac31e837b0c8f1c943648404849b01642ed8b6d1a1632e464683e702ee074405882d90c7a18fc32087250e4e1c5434486750cd609340f581b30a6612bc13c41b98a9a090406184650371153600185f10bca17b42f7866d0a9a024c323454d8a9a119400185e705d63372336c54d08ca16342cb83ff07f619b422b454d800617c42f285ed0bde153404983fb0c8f0ecc1db8025179d15362a6822b0f6611940a1808700b2185c68583e7016218fc32087270e2a19d435a866b0c8e155c26e8a7919f23dcc646827d02ee06ea323cd0b07ce02fc06286e68a9b119404385e50a9a191c04983fb004a0eda3d9c0630286000c2f885e50bda17bc323822b0f66024c1fd83b3076e2f3e06682fb07be2ed606885668f67119404380591a160f9c05886410e2a1ad433587b30aae137453c8cf91ee632346878a8383aa3f7253cc3e700b20dbc1a647b3810e1194685805907ce02c432087150d6a18fc393867500c602fc373c0b907fe33e41b787b30dce07923d9c05902e2004c0bb8349203e3232373c5f10bde07f437380a3015201441ea46e78be217bc2f383db179e026424a8a828c8f1194043854d0c8e06e60dc90028a9b179c6858ca507ce024445781fb036e05c40bd854c8cdb337412390131999191e2f38091048207ec01885e507f60eda2a6c05919f2342c6468c7107fe0f9c11781cd0aae137416c43ed84820b6e27d855683730fc42328087000617c42f285ef0bce06dc04983fb07660edc01882f105f60f7c0dc824f194e09040fd424f810e0dbc7d541b98bce088c11380cd03f6034464c41b780b2179c6528d0b012222bc12081fb06de32340bd822f18e2050605881cd007601ce3208fff00dd000e00181b90192031c2f2824f00e631347968f730cd901ce0398bb502da050412785e50bce191c0db82db1e5a409415b8a93151e153453c42db9a0e0fb41f48ff0836f191c03980c70192000c1278bb502da0b6c0b58141201a06e482c8fcd016a01642f280b10c7a18fc39287270c52195433a86bd0dce1a2c79687b301ba051415b8cdd036e0e9c5e0c00700d91ece6118c290c620e9a345ccdb056e1a2a323c073018e0324001824f176a05b416d816b20b21ecc3234073818e0324001824f176a05b416d90591ee6328c66d82b700e52ed65e08f648dcf33a460682b703fa051400781e48c5b179464f8cad1966183456946179862119461442db85b608ac1168cdb1ee633a216dd059193e328c7b9861682830b6c0b581430c5a02bc039800320b2093c3d980af0282050c80681b91f9a05640ad8a7907d20fbc7f88c2918022f3c7cf8f8318e207f40ba81e50cee1c5432686e694f32f9c1f18d1a8f67400c1f78cb280e7093c80681b9000641647e680c9018e01642ab8f731a0a328c67e838702b61a2c5e586771f3e1c5483780728c5b0b6c0b5816d0006416431687b31457185c51547b385b606e400190591f9a0164058863f0c821c9c38a86750c9a05040a1816b201a06e400190591f9a05640ad86e717c62ed47cf87b28d1705640ad8bfd17963e7c7c1868b18d9191e0dc800320b23f348068c1b0c8e3e7c83d462d849e40340dc800320b23f3406480c70aae3dcc6138ca319b6056c1158bcb1f3e41bc7e28c6c85b70b6c7b28003037205bc7e0824f0192031c7b98cc880e718b403942db8006093c16d80c9018e179453c90771a023fdc1fa4a799ee634041f38cfc85b7000c82c824f14f205a45b4822b056e06e47e680590bca02c431f86430e4e1c2c33a86a917820b6c6808d271e5a05640ad8d0d18122f5c28f8f8303fa07a216dcb6904560adc2328be70c1a0b6a5f3c5e51efd2f0612780030192031c7b98d01094633f25b4c5e519b63394796846519b929e680184651959093e1278f649457327c1168ce8892f183424b47b398362ed46098f830d1705d434546e780b2044233cc0b5018e0952336c00320b206e480a8663a032316a1d3c51f074d191e001905903722efc61f461784563dea127c345201a000c82c81b9019202ec03485f10b0a17942ca85ef0bce093c1f883eb07ca34546538c511a32342c0b6837507660edc66f82fb056e0e4c2698cef07be29e42608f9f18e9093e06480c70aae137400181b920b23f3405d80590bca093c30b8cb11a3208ac1b780b10c8e1904202871507721ad41d9834905ee343a30bc0590192000c82c81b91f9a031c2ab84dd049e0dd430b86630d6a1adc38a870b0c82193c058822b187e32b40b5866d1835198e02c834c8c2f032400190590372))) (q (q (ReplayFast.packedGroup 6 0x100422b434f869e3d92233d059195a0fe432087150d6a41643d98ca487eb190c38586e500e6125c233434f81c24164039808700b217942ed85e708020fec1ff834f19b62dac6518d0119f2037e15b822b151e2a4c058851d0a42182c31f87270caa037c0a2434f810e01641fa80b1069e189c1158cc28c4f038482c834f19390fd61a783fb06de3004661434f87fe1004070823700ca16342cb8553038e0a4422b40e18006179c7d280e0828308a47c540e18282337c0a080730006179407083e1093a0f842f2834f20ee349c1f983ef07ea209a1a7c3e10bca0b6c79686511a290386070814116da01cc2f285950b1a0ff420088af17de323c27f84e3159903860438059028203841a786270162190c38586e51a3634540398496869f000c16d823b00ce2f2c6478ca7045e05dc37340e1828201cc04380590bca179c1a78627016218f439286291a2a323c68d860d15260adc653905704f631d206fc0e101be16021a7c141010e01641fd83ff1a16323c67e82f7045e02c432087150d6a0d3c334c4e11a3105060a08bf716d90e960488235019906de04983b28283021c2f281b7028218d41d28c8919b6019c7968f65000608ec2ab8bcb09ba339c64f838704522f5a31ac5e507ce0f8c33443a5828206dc0398003074a189c41385e51e5a021c02c80b10c7e1c9c35e80730bce18d41c287110d720adc54989311a451ae631f87270d7a01cc04386b908cd1c4604380590162190c38586e50c7e1c9c32a80730022051415b8bbd08cd18d62f28f2d0c7e1c9c35e8073010e179c3d28635056e2a4c3888931874e24c231ac5e51e5a019c31f87270d7a01cc04380030c6a127c58f8caa904f17942f38d011a0e18345498827056e328c58fc23517950e9603980030bca179c16d823b0aae019c79684dd17962c7c1d28c9519060e1c15b835914ed0e960398087000601642f285e7045e02c431f87270d7a2f5c1c38d0f19620e941de82b717b61ef406880cc97af0164058863d0e4a1b24202800503aa07346878c7f077a40fc5ed400580b202c431e87250c5201bc00282d8963f2c7c2518c929797179c04881f71783094c0664b1f8026021c02c822f01620b6431f81d5039a1c9c6878c7f0caa19d43189046828306dc0a08cdb07fe3d92498c60d1a191ae62f885e50bde18d43068403074a2c7c801824d07b518d66868cad074a09341de8bd6828306dc02c80730c6a0f840438627016224c435c86430e161b940a0838507c22ef624b8d1e926318fc39386750caa021c5f384670c6224c20a0c7a5028124c631f87270d7a0f8405c80bf00e6021c5f383a507720eec1de8cf717be014405241418bca3cb4321870b0dca18fc39386bd00e6179c0a08467056e0d5453b414187c2032c05f8073010e125c0a08d0d074e32b23d2c63d0e4a18a402c8bc08d7301cc2f285e71a02322c683860d15260adc651905718da0734498463587c2032c05f80870bce0fec1ff8cf9191608bc058863d0c7e1c9439386350caa19d435e86b9074a001c3188ca3049a07dc5e581fd01351ae611780b9017e021c1dc83bb077a33ac5e5824d00a2328c3d280a6836f0d140db82db0c4e0dbc1f2808700b202c432087150d6a1ae2388c4a31a4d1ae61a28347069a0bc417b8c0d0e2234420dbc1b719123d941f28073010e01641fd8cdd05ee1ae42a684e119cd1ae635986b50e4e1c5435e8641074a02c41de82290c772f1c1268c9e836f0f940438059036e189c05886410e2a1ad431e87250c520dbc1f2805917820d1a0dbc3fb019602fc1b783e5010e01642f38c01016208ac11781b719060bdc12681f7068e2ef40fe86b9077a18ec0dc4c0180b218fc32087270e2a195435a834700e6021c00882f7028a0adc0db424f9eca091c127407380e630045b64c1785e20bdc6068d0a98270b6c7b24c0d8bca302604983b6980301cc5fbc4011ec92fbe1fe8cfc97c7019411b80cc85b716542c682da979f09147b94b718b2a163411d85570d3a13ea5b6c5e50006127213cc08704f11b9e02c855709ba1b9c68c4a838172032c12a42db84760b6a457c4011a351ece82c82f700b20d1c1b98caa8d3b1794336c3fd0939119e31e87250c5232cc04888af192e09ec34e446387c633f216fc5e5202d09e606e81eb84fa3f420f4c087056e3bbc2f28f2d04f2349c68083f3045a0164058863d0e4a190438a86b508c60194321870b0d5218fc39386750d9208dc68a81e90cda13740e181c702e209dc0f5854905bd07a604985e505e207a2231cd271a020fcc02c8c9309c60d3213cc5e51e5a34041b78d14849b08d483041ff9f8233420f4c3b5077210120dcc037013501ce7b285e5037207a40498f2d07f60ecc1db8d0107720bc417d8cf3007a0da468a808700b20f940ff82230476091465e8c9303a201ca0ffc3e50aae13742028efd0cd907a60dc8d0d08ce2dc40a1808700b2176c68a83e303d2088c11d8245048e090465e8c9319ca32b40e88177016218fc32087270e2a19d43358f8703d63e2c0ff852104f107a60dc8d0d1a2a0f8c0f48463195a155c26e81b91a1a0f8c043800300b2179c3448ce505de09342a68d011ee6324c692822902ee1b9e0ea82d88a9b0f8c02c82f70a991a262ab84dd07c6021c02c822b016218fc32087270e2a195433a86b50cd618c43368d011ee6) (ReplayFast.packedGroup 6 0x33404683db03d633745b48cdf092e2f1a0f5c5e50bce0adc3d187bd0f821ee430b839f04fa323206fc5990b1a0a9c00185e50bce2e1c5bd8b931dee037a0f4c23b0b32163415380030be217942f78b8b193e32946418c1b00c2034c13e807307fe033404687ad0f5607961ed839f0f5101ce2c6859700e6115a037c6630ce5003e7b2811100de314400782db088e0512037c23b00de018c00180e105b6111c0f28ba701a6033400c8003174e018c8008cd483cb079423284a31a1507960f282b704fd079611d8063000617942f387bd019a034c0a9cba5093e2e82037cca502a632cc1f78c8300ba30fc0888fcd00de02c20abc12b00f101be65983ef1906017432087150d6a055c223806f1945055e65684650c5901be17b806f194e0d241b58caa82a7329c16f8152822304441158229191104462ed8c9e801f10047e68157001e04420a2c4a318ad003e1f083ff1fc202c431f87270cea195420080b9047609540fe800f056e337c2518ce4801f07940078177028a32342328c9282af329c0a9c4a3195901ce20082da8007093c80680031ec901be65984e31905000e0398003076601cc001852100de0e8c03980030392055c0a982db03d21a7431a415380e6000c5e78be3189a094c0a941e9847601bc2ab84dd074601cc00180590b32163416d80671796092c15381ad187a316411781d50cdd055e1a282db16da055a0e4c5f10bca17bc047808d01262ee41ed8497189d055e039800317c6094c0a981118c92315a037c0730b1a165c20083ff02ae01bc0888c5082af01cc1ff83e1018a02fc11d800300b217942f383f1189a022411581ad02ae02c461380d70c821c54326810f0c4a09f4645406f80e610041ff83fb0b1a165c0378c4f022306b422b406f83d641641f080c5017e08ec00180590bca179c03781ad02ae00b406b81c309ba15340f486b704561c2c60d864f022101be04581eb20b20dbc03983e10476092402c8c3f04560e9c05883bd0c7a2ee4392862918b2410c0e481db00dd07ae03983fb07c202fc11d80030bca179c1db8c8d07ea313c117808903d50ede1f080bf0476000c2f285e7076e055c01681fb08ce08ac2edc22f1905119e17b808b06de01647d443b780e60f8461e822f03d2138462c43a380e6000c1d183b39f1e311a1d1c073000614841d1807300060ecc1db8bcf1f1e31321dbc5e507460b6c79683b30476155c26e846704560224001805916e218d4058863d0e4a1b241db8c8d0bb6343a1dbc073202a0e7c2028387094634921d9c23b0746155c26e84670456022403980590bca0f941b78b6d01620edc31e86410e4a1c5436486b514f2101462b8d0d0772023c1d945219f1e31421d1c07307fe0fec1f080c5017e119c1158089000601642f285e70162190438a864d074618943058c51035a055c2908c2c8c4b01cc00180590bca179c62681ad02ae309c01680d7021e09dc81b460b80e6000c02c85e50bce0edc62781ad02ae30a4290c0d702210e8e233808904560f8402c80b10c7e1c9c30c83ff07f602fc1d1860b191e148468543a3811201cc80a800300b217942f38c4d191633e40ab81770746035c072801500722ff2305c07307f60f8405f80030bca179c1db8c4f191a07ae0d681571852035c0f5446780e6000c23390591f1e30fa233c23b0006179423382db0aae019c1a28f2d09ba2f2c8018ca7190632c404583e3045e176e1c38bd688cf08ec05f83fb07fe119c1f883f5045e148604583e100b202c432087150d6a0edc3348fda87e301cc00185e50bce31341f88ca288cf01cc00185e50bce30f41f88c8287eb01cc00185e50bce313c65283f19fb2055a1dbc073202a0e7c1d3c08b06de01641a7c0b10c8e18f20ffcca520ae31c20f4c059011618942a640e188020ffc81840df856e09f450f4073a01a000c070823700e60f8406f81ff01be0f841f885e5093a345206fc3e10bca0f9424e863480e70d3c070823720b2000c2f380df00e60bbc13b829703d207fe3588f6483d3021c02c8ca703fe08b405886410e2a193402c904f185901ce06f834f01c208dc82c807303d21ac466f8645194e17942f383b683d32fbc0f48ca703fe337c31385e50bce0adc3068a9283ff346c0f4c3ff19f9037e1a780e103fe0d3c070823720b2021c02c80df03d228ac0588cdf0a42021c02c80e120b208dc1a780df03d228ac1fa80b083d301642ab8ca709ba337c60b8d1904560dd47f240df869e038482c808700b2037c2ed8a2b0162337c31f87270d7a0d3c2ed80e120b201cc043846703d20fe445783a71a15176e2008d1481bf0d3c070905900e6016406f8a2b19be021c02c80b1069e0fd603985e50bce0fd41dbc2b71526183468d40df810e17942ed85e707f6342c66f8b6f01be329a1a7c34f01c2000c11b8fb4869f0d3c07083b70946182c7b24645a0b201cc00185e5093a189e2f285e71a0232b46938f2d056e1914686460b979e2db468043b7869e128c1db8f648a4318fc39386bd01c2416400185e5093a07a603980871a4e32b40f483a71a190ede1b7834501c208dc82c8b6d19ca01cc03485e50bce32b434482b7076e343224bc3bd0ff10ede3de8a7707660edc18c8392869f03841a78fc1092e3d941ff8cc8892f125c7b243a785ee0e9a24bc597069e038400182370bce0bbc14b858d068a)) (q (ReplayFast.packedGroup 6 0x104200ac6230029161630d80148a9b186400a414180ba05022a5c0dd021f016c0874521819e01147db44db80ca40da26cc5a9204d135e2e08f5e89ab024479d44d38b563c0a1d7c093075d02ae04680aa814f023405344978b5a13520e0c06503810ec604983b0876b024c1da41c580ca07120e1c0650385071e03281c683f702440fd41f3812207ca0fac09103e907e604881f88593179c16444378b5e10da241c5e5090512162f28484890f179424344818bca12021afc06706bd04a6031812880f7018403d408180c20202052c08d0149028e04680a28153023405444898b5a134a233c5ad09b5118e2d684d6887b16b426c443b8b5e10f221cc5af087110d62d7843487eb16bc21d407d80c201f21f8c5ab0bb10ede2d585d6859f179c16742cb8bce0b2a163c5e7058d03ce04780f282a3023c0a8414f811e053a0aac08f02a90ece2f2848880df0e6c037414581220512001c0031ff90e9e2df85d48747012477f435180062e921a5c00317390b7e0018b968503000c5c6427f80062e0a13cc0031725093e0018baa849b1c3c341424b8a8a08620ffc15b02b236320fbc05d04fa413a03cc49d0836121a039ce6704fa3882037c00f2092003c2f382e7001e16642c6806f1efa0a8c03980d303ee02440a2801d024201e20fbc073001e16342cc806f054607fc06981f683ff034c007858d0b320a8c7be8fc7001e05a411c80d3011a033402285990b2a165c109900500fa062c08c8033014a0d4418c830a83ef3df40ab8bb083cb01247974157808e055a039c11500df003c11c85e705d602ec06080b500e6179c007823905d602d406080bb1f2217c42cc85950bde165c03781e5008a3e4c81f807d0262062c07a8033014a0c641ea41e58bce003c11c82eb016a092c12a406f84ee01bc00785e704720bac0b68003170e3bdc0f280030bca24b481f8b83039e2eaa0f2c00303ca19ca037c00f0bce08e417580b5018202ec0378073849a051400e807303ee01e2039c00303ca2dfa037c5e7001e08e417580b5017601bc12a80c90be617bc7b282db03fe179c007823900e60baa125c5f30bde07fe10f80491e5e07de0988bb080df000c5c38b8b0452147c0378bac8377036408741ad805e0d020a2c5e7207504560018b90801f02c40074111832e3bb2058c1ad0b1a165c7c7816708a101be045805d0006179c11d8ba107c602c432087150cd601bc0dd817102ee07ec5c5406f8476000c26e855707fe2eac2708b9a801f0454627800f20b201bc0888c4d05ee0fac1228c47187e08ac7e68c5118b20db402f80b10c821c5435a834909ba155c200814483d705e40d441e982f2069a0e4c11f08a5045680681151ec9054e1ac8452822b045466f84a519c504560078237022a10042ab84dd022241647e68153194a342c67c8d0f0456017c1f2836d0a95054e0078237022a10042ab84dd022241647e6815301a607ac15b81c9022210042f3805b00be1d14613816b17c507260f481c883d7416465384a5195507a61f58462839308ac0698065016218fc32086430e4e1c5438586550cea1ad43548631050209dc81b801d005201f45f1836106921a2a0a9c00317162e845cd8bab04560f8c02f82f706da3f9208acf65001e40c4088c3ff179d0386120855681bf0184024807c807f02442f985ef0bce3ec40fb400f8bda402c2f3800f0176031c06f8c47189e30f4045805d045e03840378c5b20ae09340fb83ef18762ee40fe803f022a0ef462840e1987a08bc02e8c4f0116032406380bb0bce155c62c8c5109ba0f8c070905703f630ec0b881cf05b103866278c5107c6031c064855709ba31640458c3d187e05dc117805d00062dfc33780b1039e19046228c3b0e2a0124797866b025e06ec13e8c0e81bf3d9406f8c8919ba000c5c980e1001e02d406380c1017617c42c285950bde179c66f8ce70222077c82b824d03f618ec63384d507b600741de81cf00fa246c1c684c119b1044606f8cdd19be0f8c00780c70192155c26e8ce719120d2c02e800317260384043811105b2073c633804906b23bfa039c045016a030405d85f10bde01ca06fcf65001e032406385990b1a155c26e8153191a343c0e482a7185209f406f81ff039e239a06fc27d01ba08bc02e817701bd0726685816b094634320a9c00f0192031c2ab80e1016a030405d80030be216642c685ef0bce054c15381e9049a07ec1ed801d039207ac13c8b8683d709f482941c98496050c0e441e98b3216340a982a7001e038404380b5018202ec00185f10bde04440f481eb056e093c5c3804500e701cc052424f818e03242ab80b50182000c127827d16f6011413cc35900f9093e0bb805d018e03242ab84dd0bca179c5108a1f03760e8431041eb994e320c60d83e304f107a62f885ef07b62efc15b81c920a609f482a41e582b62dd20a9c00f01c205ac06480c70aae02d40608153023e0d6404041538006054c5d341c98bca179c5108a1f073e2872070c00f0192304a007cf65001e03842f38091046a07ec0118bca822b3fa404d40df822a06ea007c00f1ec901ce1ea838d00f9003e2cc858d001e0a9c00185f10bde08ec06f8673188e313c5bf8c3d181e314403080d304fa01cc1ff80cd011a07940e440df801e17940f4807300ce0d141ff849d047616642c682a70be217942f780df01a6) (q (ReplayFast.packedGroup 6 0x192462c4c6d804e006408447e985ae1fa2635c25b1e21319e24a846a98c3024c0478c5f8836121a0dcc03700da41440dc478581fa1e1262ec15f02b2369a5c5cb8b0b19316e380842898b31c8c2e74c579bc2057c6d04c5582b2056c6c44c5182b636fa627c23d0302070a626c237187d312e2ee85330a923da2623c5f50bda31160c381890b4131062d081891e4530fe0bc81c2987b12345b741f3846a08240bd81f29877012403d44cd8a06133239bc7370e2d30de1a98032985b018c6164c31895a132a155c2ab076d30b603384549853014c0834c27812208fc0664c2384860702610c05b1f45307602b8032983705d4100903c982f12dc2e385a09827027c10e483387ee20ca10ac215181f03440534c01814a08725ebc23905dd042e072814e820b042c00d8104972f0c3421448398b36122241bc23f05d91e6620a8434878f0f1c41b86150f3120ce180835e905319140b0481f8cbe1c0a407c53b0acd0d0e29d860886730ce400f83428ffb185430447f385f60cea3ccc3c70cc620da3b2c2590c9209ba380c6410bb5195e2458415086d0f1e32b871910723e841e387651051195e1e388290e0220cc29789308cab10541fa43c797ae1c6436e86570cb20f1c4078655010e02143cc8160878f20e4043808b010a2e5c5cd881f09160fd4186832b06621fcc3fe8403078d2ff619883f497af2f5c3f988390b662fde22f85d097df14cc293c7290c4a149a5f3c12117bf172422b4bdb8b920a825ebc657107216cc2e8845b101e2f3e1958bcb882610e25e3c32b08752f062eb8bbf8c7614a217ec59b092e122402b82fd06752ef62098436974b189433f47658a1e1d925d0c33108792e0e2e481210541197616a82c88caf03dc32b87190caa2e8232bc8390cae203c22d8b7e8caf104c5d280f7010e022c04281610cb6197432b871b0c623d145c1845f09421fcc2368f61103e1ff424583c717730c3421a4bb18b9204842284ba5894a2e925d6c32b1e712eae12b8270974f12d40194ba5907216cc2e887190caa03dc5d0c087010a05825cec6050bf615725cdc49508d92e5e043808b080e1054237881e8e43190439085d097271eac5c8c409171b1b7c5c5c6d508552e1e38c865502c12e0e41c8b7f8b6617425bdc71b085615c42e84b75896a12cc0194b71882a12025b7c41b09052db61288bc096d70b443044b698e363b7258fc0fd02c12b363238204952718ec2eb4a8f857a3fd432b4a798bd615b42e84a778e52096c7fa82bc945740cc2e64a1f84b60af250ec17b03e924c604580890f5924b638d8702923740cc2e847b38f661b7a3ccc0fd0f3122be15e88278d3e1ece38d85d08f5b12b429447ab881211ba3d2c23f0586408a3d1c01b03451d1624684868e730144052473580a606a2399c5ad03511cc602280a48e5f126420d84808e5b058c075814e88f711ec079409b8b423c3c01984b30355010602083c3013513b62ac860889cf139c27685a0860712ec2d0427d860a0c0c2d041b59f2e06d20fbc27d03ee3e740d9407380e63a4a395c6af06751c9e20984348e4b1754159471d9e6a06a213dc17304f63e5c0d94715851e0bb2389c69104e51c460688fca8e1f08e412a46a580a61a92386c16b02511c2e0af8da48e0b034c366c0470d991bfe11d82548dfb12ac26546fb891e182237ac2ed04c63c8a378c16d0de11bce2098f608de3091c78346ef899e1682375c48f086d1b9e78781a88dcb0be419d46e380620cf236bc6050bf6159a367cf2703691b360988fb68d933c3c0d546c59f2e0502361cfff00e11afe1ff82f906bd1af60fe80a28d7705a410dc0e30251085e10d8605042d1ae678984ca8d6b05047ce854a8d630be419f46af85fe0bf42d046ad80d61aae7cc854a8d53091c176464f8c523f247fd419b8336193c33b46a581c61a760968102854b1724153429d853a164c15242d980ba0b62309c5dd0c25113e22784508d2f0224826468b8bba3fb2344c0671ecd1a1e2ee8ee68d0716ac78f467580a63ca2339c5e71e6506e604281b88cdf178c7a5466b8bc6406a334c0530345199e2ee8f508ccb0e146b9406b80b201aa038c05900e101b602c806c8a57177c29545278bbe149a294c5df0a5114962ef85248a47177c291446d8bc211b2234c5e108d113262d284c88997169426541b380ba06ca04dc0850135079e04481e68693017c1a4434780be0d1a1a6c05f069906d602e81b48227016c08942738b5209ca138c5a904e109d62d48274885f169c217442d8b4e10b2215c5a7085509be2d4826e8b9f168c2e7460f8bba183a15cc5e3057111be2f0846e88d7178423542bd8bc60af215dc5e30575174e2d185d28853169c21446118bba1842262c5a50989131e2d284c68cc716ac785415780c6055a330c71d0e25197e38e86ee8bb31cb42ec46598e5a1afa32ac72d0cb1161638a85848ca31c5437d464f8e2a199a326c6ad0d49192635686968c8f1ab434346458d5a1982321c6eb0dc5190637586d68c7f1bac362463d8dd6197a31dc70f0e0918d638786f48c631c3c361462d8e1e1aea313c70f0de1189639c86fe8c471ce437944118d561042310c6ab0e19186e35586fc8c331aac366454d8e4e153230bc7270d5d182e39386648bd71cd42f545db8e6617aa2ecc72b0bd5175e39885ea8b1b1cbc2f544118d9e) (ReplayFast.packedGroup 6 0x7d400e817b0ab203446e88db71b62073c3a845598a76022c04285591b6e1e646d845598eda0ee405544f98f1614fc26a80ad0a761d8c27c81a5126113e60438085011636940b384d51b6e156411a8dd11ba607d426f802303120f1c1d283fd09f124c6042808b1b6236dc29d87999b7a072c3a847738802090406647638eda0ee405447518ec606643a840ad8f1614ec2d4876d0a7e177c1dc86050a5a003400080ad010e022c042808907f20ec40db8031003e0bec184830108fa06ac3b98d9d1c5638bc71880a7042a033c7198e2d1a6e0d8c0eb80710c523eb41a484af17811dce043808509aa07e40fa80b7047e090405382c91b56368c6cd859309c613fc1e347718eda180c29680870116021429f853b0eea24c4383863f0c860f2c236830d06261dcc3cc87708efb14fc3be4a938b260b1a3ffc3f50ff703dc13a479582f207023c8c5a915251db629d876d0a7a1fea3b6c53d0a7e14b404280890eda06643ff8205174a24c23c7c263053d1e2e301852d010e022c042853d0a761e6c3c5879512621c1c31f864307960c34189878f1f6a1e44237840708693ed6301852d0f3614ec3ca89310e0e18fc04580850a7a1e2c1e583130f1e0c343cc4fb1846e071a7d5c02d003606a27d4c0e3003600bc19f8ef906793e8e0bc81c49f3b167427d4f999f3201b27cdc049201d3e5e2008f9582da12727c9c05302113e467568eb70a3e39f278dc3131861378e2e384b109e90dc66f183708ce73c8c10486728ccb378c6bc86651af5378e78d8de29f1f172422382a28e63033c3984f8b882a120a7c3c16702153e162d086af1f0712e40194ee58b663b9430744d5830213527c0cc4503f51be61fc847d09391bde00f81028ca3171427a451582d20bb225fc2370385001e1f284e1097e05cc28a86f90dee19443058fad0d960d24003819d0a7210127bfc05101453df629a84c49a0316d42558d010b9d3dee12c85809ef3101c2144f73881210a2691c1731a453da623e81509ecf160c22b4f65834610f26dbc085011636da6eac15f1ba936a60af81591b510306031806708aa0314060865709393d7e06c8ffa9ea312341ed4f4b8b360fd279dc48f08753ce603380650b8a13ea799c06700c6166c2c784569e53192413a4f278b26115a616c49318593c962e78f1f9eaa09c278dc37306de0dd4769427b839a09ea785c7371f41348e0e58d228697009400b85af0b5a0cfa037c06f069532ae655902c9e0f123c3934f038ae609c2764c7190d1e32726f1cde3070a0e1c7664de39d920e247654d8b9bc6056c6c540098d6e3f8c78b861d00123fea777c4ad0a5e131a6b8ceef1ae13bfe25884969ab7166c2c784529aa3356c6a84d719ae2019c03083711af13bbe6b88eff1dde0e240338ec89ddf369c777845f0fc13bfe1b983751ae23b4a77ec68f04e913f627e858f09f13be62478bbc86d30da47504ef782be05646d143438b5a0d0a5fec413091e2ff2773c5b30c1d35c66b88387070a3b9c777c0671d9935c62528ee700c2019c6b84ee786de0db41b580611af53a7638c8d358d1e09ba697c19709b132c665885d29a5b34bc696815b1a6934be0af81591a5d399e6f08d609c8b0ee41a04e378a761222710c3170c2e18aa6f0c36f06f63a726efc06700c6114a6eecc9f04dd361e06280c100ce018c6c3849c9b4f17042ea4da18b82363603380631b13104c2294d878836114a6adc1cb1ab534f60e98d3c9b0b082412a46d98db240b26a0ce4503aa35026c0c54308cd35ce0e68d789a57019c0328d27896213ea642c601190934962e4827c9a47089416c4d1f83f607d4131836585a20b22179c2f306ca0d1a361c6c30d95346e78a835e9a2b0ffc1af4d1185f60eba687cf5d0381159600e81028ac315842fb85648cfb12341d5872e8c43033c03e455183ce19f431085509a1b0fec685c3090761341e2eb863b0a45341631d86e0915721c407e88aa9a031c6437684c499fb104c67cc5c90b4133ae29a8cea99ef12b42624cf38b921142647c5710ae6323a677c41b090220cc22b4ceb861e14342624ce98b661732672c4b109111fce24b848900ae1fca671c5390132175c31883cc99bf17242264469892a11a266ec31d065e00ca0d6c01b0359336e02880aa99b316a43484cd5896233461ac84fa999b03dc13941b5836a01c2664c5a308be246a65fc45f1ead32f62de84af0b0132ee01481c0997309241034cb78b36125a400c539100132d62a386109967377c0ad8d8699631c64347902c995b09c4655c6490e461742653c5310efd32960468019012200a40d4821e9947143c7764ca1898e327e3138692993b096413841538b8a054a64cc15b1b01325e2d182d70d0d20a641485ea8d231a4426c4c958e321a3c26c4c93895a131a3f4c7e902b61fa4046809102b236125bdc5a308b6176c2c6864116f52006299880099171024215474d8126023c2458c8a8e8f1d1c07e874c991f10ac646c2710db3192436c4c8b882a121a644c02903453216399821e8d4318ec3504c838bae189c26247e9811a02440478d9d02be37723d3c63b0a490b9617287b50fd21e9a640c4b10b4131fe10f8c7b803231d601481a898af2a4c2924c5198a238da172c0bb017a0b940138129011a315c0968c51011e38da62bc08d011e315662a8c5698e3102424a8ef298b3))))) (q (q (q (ReplayFast.packedGroup 6 0x302417d830903be0e6c09f82c5041210f41e885a9087a077c5478fad005e007c08481df1f5d044628781109f5f1ffc5c94fad805e007c0848dff958a2b9456b8acf120e125407e81971be90f461cd83d113a50b160788c0905f60c240f882d1058a08842448dfe8f6716cc3d94b938b5203f46d58b9315953d9e2fc85669bff1b8460447fd8b561ff2370c01f03510f4661886e113950b160788c09005e05440b182c506120c1c16885e71e5a0f447b385f50b4215842e280e08db71b6c58f4bbf9b6e37fa370c9cd139e1eac2568bbf0dc13d9e7b386089ed3116c2174f338046030c0fd40f1891a03c45b747378e6e1742295c4af0a9214aa78fc17b08793c6e0fd80c300653b96261842c9d930ca41ef4ec19d923b72742cb6714ba116c12c80fd1e3e3b72741c73f0c213a0619a8e79834210f2703c3270725380e6fe8e070c1a380a726c71b1f4138c679f82709b6f168c2d389fa9a6f063413a4c078bb21c647d0479981fa09c2078c79901e2301a674c4e11dc92f062ef8bc0990b17742ec871919d1311e2f585d70c9a18ec642478d8b4e116422d8dab160919ee2d98eec81e311fc24683ad0bca024c1cd83df0f1a38b433d80f1027e077c69b8e328cf71e347168093091a0f7c23f83ad0bca19ec078c0f10b1e311c2b081f3092d311e2fd855b04823ebc11046ef81fa09d2078c5fb0bea311c0fd80c3046a00cc11080f10ddd19ee7168e130e5a11fc1cd8e311b6e169c0ef86150cf636ac72681371156374233dce4d026e19ea726c5c9055938c61cd81df0b4e37fe4e98dab139d36de71685fb188e36da33dc67b1ba337fc2518e029b6f07ec11a8e4c8fdb3eac110478d891a0f7c1d583ad03be024c0a681f11b6e1e343f68e309b6f07c40a6848d07be0eb40498db7064e0cd401987c59ae21f126dbc48d07be17ec1d583ad012637442d381f1029a12341ef83ad03be024c1cd83291b6e00ca726c1a904411fb619a80331ae21fb2719c9f513f2204e2d28daa8f1b024c1cd8327065200cc3c68813101216a46d54e318bf6024c6e8c33f002e015c6e88dac9b6f1f546d587dc9a6f16a45608ac51b6e2992603cd371c5a301a41fcaa915ae2b645348adb15aa28b4283883e9c5f060411e81fa9c5b007400d81fb018e053a715c0b7016a07ec016814e9c2703940844c078f32123469b85e5180e082c3b64dd382f606a2603c609180e36f611a8566980f07ec0168109180e057c6de4d378f3211fc24683ab075a179404982d1029a07c43048d371b5a00cc1ef80571ba3094c1104c07980e128c6014dbd97a2128c5ea4d378b0634da3ccc3ab075a0f3c050809f0f3136de2978a769b5b07bc0a580cc8f33083c3cc8dad08ce077c1cd8db10b522a3e56285df151e2b026d8c9f513f22e942d28a8e9b5b077c049839b029a07c401988130f1a16a46d588091e6610f26d5c5df151f14bc5474799841e119c3cc483f8a92325a3ccc095107e1e626d2c42b1b4715fc1384a778bc629da547c4ad178120fe09f81df012620fc5478da31b492a3e6d2852f151d22be12d88ae951f2a3c5344da594da2a3e07e825b151e058241fc13f03de052c06687d51b4a368c41f85dd1051369629787dc9b47177c414c5a701fa20a26cecae515c6366e2ee8d578b66246a69bc06300ce115a680d0330ba51e66106847f0bca1e64016814d19fb07ec653c2410ac11ffe25287ff09423b02642c5290afa12b415e89be8f3308343cc85609863274c29789ce974b178c2ef89c08f33083412080930ace17d42ab87870f3120ae4ea882b0a1e2352293c5df0a4d2b360b1845692630ab4669492d8bba177c50b482b93aa274c4e789d719d212b449685288fff109c2508e128f3300cc2e28c448f231404680478b8bfa3212117c41b176107de11781f68efb14bc78d47758b5e33f23b6c53d0acd1a5e11586968d0f168c34346f982ce1be23b1c1671ed11d462978c308cff05b435441bb80b606ea310c539194d13e6022862088f7059c23d43c7814a014427c40a98a7e14f41e380b901510f1e29f853d0762007c05540ad815a0f1c042808b0a7e14ec3c5867f034a36c233fc53b0a7e19fa1e3c3c7015a0214044878b0a7e14ec0d2867f1b591a1600e801f0ab307d406583b0878f1e2c29f84d50ab21db41dc8685019609041d88301078d1a1626a876d077207d401883b107f60fdc1e3c5df0a5a022c04484fd078e1e442578528815b1e2c05687510d0a02dc29f876d07721d8a3b8c57b08dd1d8e0458089015600740fa8e8309463a023a8c78b0eda0ee434280b90762007c29f80aa8d0b1db41dc853f01511a06241859f1e4519fe3a8819703261dd22acc76d0c0614b4045808501121df429d882b03320814342863f07960c341898727102913e600f804d0caa0ed210ac0b7017207d401883b0815b1e2c3b686030a5a021c04580850112124c056877d0a7620ac0cc82050d0219fc3428f3f1e8a18fc23683cb10460c341898815082a1ffa056c78b092616a429680850112177c05684f9042a06342f58acd0ee108560458089010a36ec29d876d0a7e0ee47268559042a3a140228d5703b61d422acc089011639340428dbb0a761db429f83b91cf21d8c06785588ec70214044808b1b76029c02285599aae075c3a844f9815a1e2c29d853f0116021426a84f9016e) (ReplayFast.packedGroup 6 0x3cb41688ee51e8e03c41688e9d1e46098c35482ed04a215827d7cf9f08cd3d1e07882d101863cb416382cb0b3e09ac56681508deb054437a4f338a5e1762772c0c918120c1c566cee515993c9e2a388149e37098c17182c69dcb05940b48f271e452b3616382cb0b262b3274ec2d101e2030c7968151005e09ac60482c701962efa411c16502a1030e078848d05a21a040a5847f1046018c03380c31d3a0b1c5ef82ec9d3b0b44246868100ce018c23f8f269047024c07883ab091a0b44340814b029a0eb45b6879b104608640be82c7048e1582716c5df095a14bc715cf13098d36b612c8e9c9a0f091c2b14c1393ae30c464289d490472db401980a1043920562ef84ad0a5e341a3cdcb6d1826033236dc087010a208c3cd88150db61eaa457c8af181135c62588d058b8a16825b5cfcd18112a5e2f38b6a9443144c2838932907f0964510420b84162d2454b8bf71e5a123c1cd84130de62ef4226845519be040c2e085c50256077c1b88aad102620fa4eec9dd0ba131ae2d18bc1095212223f8c48f0fe12d260f88093041600945fb8edb041607c45a44bf7891e0ccc05083de969f03241764b49804a123c0498f61086a10dc19982fb0066038c22747ed81261fb421a4a1f85f610d2457c30909111fb617d803301ca10da3cfc1510192302234fc5a30b4a2832105c415091e120c3cf83ab1c563ccc105802d029203940fd83a507ea090419883cf0ac617ec3f6420b891e17942d7841509061e7c0498e2d027e0eb40ef839b1e363d840c4817b188a2e842d8820b0c2a1a7c1cd8b4e8417105424784830f3e38b47b083ad075616bc2f280931e3631142d8817b03122e8409f81df073618241058b49169e1a7e34f881315b22aa422f88af14d11a7e5718aad14da287c34f871b17ed2d3e4e98813139d2d262df80e10abd1e7e1d583ad03be024c1cd879f15352cce22f8c848f3f10547b08da1091e1e7c3f8c33108691e7e3cf87f51b5635c43f847f59ae21fd23cfc5a30b521e7a54dc14d03e2123c6d68033013e0ccc1ef4a998bbe169c2c68bc11e7e1b542548fae952f00b401781fb0196302254ac16505d52a3607b902c8ad30b5414140c58b5215a2012c02501892a1620e8032937f11342cd86508f5b14bc3d647718b5236ac5b045699b562d32294c50f12850b161598c62818b031460440f181e20b142b485288ddf171422646a38bc61a4e2d48c6a8ad316a40ef839b1f9e1bbc6d585690d262a143518b3a8d273f3c377839b03be16a46d585690736077c2d48dab01fa26fc1cd8a990ee22e3454b45698ad238bc79681df07362ccc5468b4f01fa40b4349863b09fa14ac5a446ef83be0e6c56786ef150e2d14351c143143e1a8c3218b9a8ddf3f3c56785691c5e077c3b8839b01fa26fc20485e11e5a2a7c54e8a950dde1c647d0850109fa2a6a377c5a90d1e1b4c2ec8ee50ddd1dc630a8770937f050c3d58f47143d1dc62b4855c8ad740b47aa8fa08ad30fec1208fca8a530b140788fcf137d11be3b885690ad614a4682846e8ee31ca45e08f450ee13f3e4e081fb019636c66048c4786120bec24449c1831205ec24b49bf83be0e6c6d88c310b4e2e943948f45138236ac62389bf028627fa4e0c9c11406050c3d54fcd87f615727e5c1fb00623022726ce4d0e793a0e20f80329c37048422a47078b36163c22646618b72152429586610c760b5474146618812177c25785b90a561c0c38386610c86095c70d87aa9f8f0c9c6724fc582c603ac0a84fbb88b6246a7dac5d11b4b1c6434786d31b493ebe2be8273085a0634186843c980f17746034fad8e32173a781cb6716a617747054b8d8ffe102422d8b8c9c3b17642c687191e7e3c0c2e74e1b827e0d925c8c45917221ffa380c7010859382e77887fe9bff070427e4d9d8b8211326c9c5bf09e9183670e8e090c1a386a5c9cfb7072119962578bc0858b03c416283fb0cca2a3e2fc855c93bb3bf438c47ff881211a23c6c03304d61c5620f85a081e717041db8455089a167c079871506c919961fd83a9019203142b08f2d0cca07bc13587ff01d61152332c20d07be08242f382d10ffa07c479681df01260e6c019833500aa0ca402586650b5237fc54785a90f1a2e4a3ccc9dd0afe1e624eec0fd085919962f382d10ffa077c6db89d313ba0dc61b8866493bb36ac4ee4bbf85da20ae20f812517bd1ffe1b282ed07da03a40718bde87db049420f80f487a3015c0d442c581e2077c049839b18120094017801f06120bec08482c507a208245b6843d105617e42ff83ed177e364c17187ff1b3937462a3855c9b273024017801f02120bec0f881ef03be0e6c68f87ff18120bec6ce4bbf83be0e6c5df4b939b562b2c56d8b9301fa12540ad8d9287db302418383090bce3cb41f682c10b4216fc070855c87db07c40f783651a3e164c0e083ed0ab920ae60482fb041a0f7a1e8c0f118120bec184848903e203c4604801f03520e6c0788f2d1812009418382fb005e007c08482c505a20f44110809303de027c41580cc8fff16a454787ff0b5203f46d58a2d1d822b626cec5a9158a2b8c5728ad7159e116c07e84951b3a37d42618e0a9057077c7d6816f05c60ab441585a91ba22a3a415c1df1c66077c4154fad82d20d942c9844c9ba303f46e8482b9862273c3ff882a87a318542b342c581e2)) (q (ReplayFast.packedGroup 6 0x2cac2998ffd8bae18ec65a4ffb81323fe6414813f0aba3fa62fc85fb0d013f3e77f84fd0ac2378c8254bab831a3bfa58fc19b042a001c5d546c781723fa2360c0fd07961b0436386d50c8a10b458f8407027e120a5d5c7ad01fa177c2d385eb0c92383c7e7860708ee2eac7914fcf9ff2169c2ef87ad0bb6190431f80fd07363f3c04c8829079204fc2418407094a10aa7e7c5a70bbe1eb42eb863b0bd619241cd8fd7196a3f3c590cb25074e2c827ebc5df0f5a17ac3248fd69ff33fc42d385df0f5a175c31d839b1fee267c4ce8cb5074e26627fbc5a71c653fc630a89729fdb37fc4144fd7964e3f3e0cc82748f5b14bc3d6419b800e066c4a685df0b4e252470bc5eb0bb6191c70b4f658062007c7b24f55819602e47f34e178c7e0e6c4e4809907960c3424484671a1a063465cccb90ac132d625785490a45253629985311299066e10a83f7000e0e6c0cd8e170bf2181c23b82cb1e460b542ce8263159a169c71985df141e28344a889b3189616ec2ec8a090e7632d46c94e339ba2205270bc19b000e179c1cd89cf0ab32b342ef85a70bb6205431f85470ab20c4c1e5809912aa2fbe30a855c8ab327c45ce87fc8337001c1cd83f71c2e2b3415a89cf13920c4c25685df0b4e176c2c688150c7e197c11683cb0efa3df404c809702ea306c287819a842b085400385591eaa077c71985a91f9e16a426a81df07ee0e6c5f74e338736001c0ef85591eaa08547194fcf931e2d1458b8b37103e06647eb4bef8bbe204c589898b0cca2fbc59a854709f91d963b285ea9f97177412c87129dcb3b947e78dab0a8e12a43cc8d931419207e40f85370a6a261240fc99b0a722c8a3d6c5330a62260210ac007042a15647aa81df07363f2c55d8ae313aa2b644b98531095a0c4c3d68199103e132a10ac2150c2a3fa41d880311b7b36f40fa4fe98c2a032c7f3c255172d3f5e2ee8eeb81323bac1024fcb8736001c1fb81df0ab23d5470b4fbb8b4e3eea2acc02d005e156270bce0f125a169c70b8fbb92a6282c4f7853906263ed604c85db0c7e0f2a7aac6851eaa00c47b2c30905f63d927aac3b113823c5270bce0f0b4e3f5a707c45b1fb537e602780a49bef2efc176452784b2149a6f5c1971211347e0cb890a997f116c74e4af58a6214bc55a4acd8a6214bc4f5400785a2030c0038bbf07ee2bd41688a9399be2b3422682ed15252efe05b80cb04a20ec410e801f01492bd62cf847f05992ba62a489d0956f176c7ee82710c8220362bf842c8fef14c42978b248a57171c22b829709f905fe184852b076200740bf80b9014a087a381c549102914ae18484ba88eb3d542e6400788ea16b40618d1f000e1c0c54b8477158a07c455b8d1f03de077c1fb852b005e09ac1d8836501922efa381c0c303e211d468f800703be17e47f08d37158a14ae1cd8deb0b5214ac58c8665167d14ae2d485df073614ac2988665178220342b7870919922bd2295c39b16362c543fb852b0e121c0c574871b197d37ae6db89e70cca27da68fc6150ace082424b8d0d0ab9001e0038ae3000e27764e980fd15ca116c2d98fb48e7f03f464789dc8e13024c66e848908ce0c240d080328a4f0634137400788ea16b40618527000e2a5c23b873f0736077c3844ab79a6e3bfc0178209172e0ec239fc1f103de0e6c7f382091dfe2aec55b80fd03be16d455e85490a561c0c31d8f3f0e7e327430882d51a3e289a6cacdeb02b63652003c1df0736001c384c531058518362d98fba8587169c07e8bc10af62a62003c1f10bf23f8469b81df07ee0e6c55d87090412156c627849708ce166c254830909060ec41618f1500aa169c5e08ab701fa2af42a4860d1c2e37e46fb8e0f0a12141c0034d378962125c24481a105f63c541d84709956e03f416885b5157a152429587030e1218ec79f86450e7e184416a8fcb027e2c7c04a8d37044137fe09f8b6e8a4f0e6c06183f703be07bc0f884750a4e37fa7f3cb97188e0ec26ffc0c313912e5e1fd85628a4f14c42d386650a4e3f9c5cb85471bfd3f9e29885a70cca149c2a38de3172f177c2d385db0c822f042bd8a1108b62e5c6354fe1884605342414fdf8a02173a7eec6950c9219042f5857708593a1629a87908f3327ac5058665141111d60ef80c307ee0e6c23a841b0f323a144098b17168a14d47ee8d9d16853f762d485dd0bb21c642d985cf0a0211342e28b3c9d0b16a45898b370cca1bbc59a4799883611d42d481df01860fdc1cd8fdd10263f7c2268cdf0b823a142ee8fe1062614d42f585db0c9219043cc4fe59b4610b27f0c45b16593f7e6ce88131fbe0c4c29a80fd0b5210bc32085db0bba3a745b34fdf9fb62cb27eec41b08ea077c06183f707363f7422685c10b8a3f7c7f0845b16b93f862d485df0cca14c407e8b7b16b13f7e22d8b249fbb36747a3cfdd1e8e3f6c5ae4f478b52177c2988bc10bb615ec3208f469fbb2c947edc0fd1d393f662d4891a8ccb14c43324e9d991e3ed223ac0c307ee0b442f38e9d0ffa11d46ce4e9d8736030c0ef8e9d1c66169c49683f71fae282c50b89ef08b616cc29a891a9faf3b947e78dab0a8e12a4257865114113f562f38263182d3b96772852687ef0c041fb83b09f9f3b945e04fcb8906167c1b24f4781fa10aa772c531102627aa74eca0d10262852078c38f00960e5a061c0f10186) (ReplayFast.packedGroup 6 0x279c04c858d0bae197c3188ceb0796276c186838e812f001c29e83f70736025c29e853b0a7e180c29685a70322080c07e895f0332081470b8b2e840b03f459e4203925a3eea0c8cb2316be282c4cd80990bba3fb2056cc8d085d025e0c88215012e001c29f853d015202b430286030a5a026407e85df0b4e3f841cd85d71052093409f84830d020c1c0ef84d50d0a0ec43328203040a04241f08d231b05064610a8097000e14f429d852d03220ad40cc80fd0bbe169c4c242b58bbe169c1cd85d70c7632d47078b20832314f429d853f01fa169c7eb4097812e064400382150a5a03f418985df0b4e2ada0c8c0070a7e14f44b44097800e14fc10a80970a76383c1d3899c812f02b41cd862312a20c4c29f86030a5a0ad41cd80fd0d82025c46783130bbe169c40a85d71b56176c2a785490c4e19043bc877d085a064460d840b081a187a467c53f0a5a177c2d385d70c4e1df40cb88ce92a3169c29e853f13061c0c4c446238bbe169c29d853f0a5a267c7fe8998842b177c003853b0736188c4e782150a7a2722311c0070a7e2522306c5c70a7a0fdc29f84f509fa0c240df83b1017209542b042078c461c5a0cdc52f0a662542003c19b000e0eac7ac400783361234103860d0126001c7f08e07158e2b24562896b154a16cc2ee8ba78a663322323c467092e0cd45d342498a6616cc66442078c1a001c1cd8ac90bba374430a89cb158a2b044b585a90a6e06642f588150c8e19242a3855f0492081c0af8274931b262c381898c9f9720542a483a713ed3746003819b0c1a2b247f485a907363f2c563848d07362b142d485dd0a6617ac2eb86470c4e2b040cc8e2d0a1e14cc2d48923033220543a88547061a37442b04fcb9316263c4c88fcb0a5e404c6424fe98c1a272a7efcc9f04e93f2e4c5898f1322205422f854912ee263420d8cb89ef3416c2b34f598c2a0e9c5f78f57a0ce159a509ca131431381e24685e701352eae13185c705451836003819b091a183404985e71fc2026c7038f5701fa3d641cd8f791b4e17742d38ae3155e14cc22c85eb0bb6175c32486410c7610ac65a857f15be2eac1394f79800e369c4b94f599b4e2b9a7abc0071c0e169c1cd892d13ae25244e989d50a66175c31d8cb5074e2742794c5c110661132703ce0f000e066c794860c942724b42d685a70bce255c50b89e50a66116c2ed858d16d2190438d82631eae284c25885c7091216841868f7881370c9c1ef848920221674703806701353ca62d3839b125a275c4a489d30a66116c2eb8c850c7632d44e88fc7138e144c46a4c818b92320204dc5ad064e0f7c24484670b36163c027809a98b7169c62d4dd187be092404a82069b5b36b476e4b698b4e2da44dc4beb81a21582306c0070c1a374407e85a71c1e2fac56b8971033214dc5188fcb15c92fae07e85a715ae25c40cc853717d6385c5b34beb834a09d432485eb18ca2fac15481049ba3001c0cd860d1ba2169c1cd8f291b5620540ef85470aba177c2d3852f0b1a197c2468fe91fe204fc0cc88290ea202547ac4f298bbe03f42d3896f0a66163479f8903032609d26e8ce0f0c1b18344e94d6f8a1a3212685c5a7073638ca5b4c58d08b62da265cc5c506b21132306c39b0c1a3fdc4e74ae995d2275a306c92d0b4e18544eb8c310c1a275259ec0991ff52c662da8fde962b0c1c6ce419b83360fdc003839b162a263c4fc8b45162e16a42ee853901322c647b283b107f63f3c5f78b3d168616d42ed863f07960c342d485dd0bb21c647ec838f1f420df457b4b19800e066c58a898f162e02645a289f907ee0e6c59b85390bba16a42ed863f07960c34187838f15ed2c560cd83f7000e0e6c2ef8b151eca0ec41fd8fcf17de2b2458c85a9197214cc2eb863b196a2b0a65cc5df12fe3ca44c64b198bbe25344fb8db71ff92c560cd800707360fdc6b790010b52402c2d4839b0f5a177c2eb863b196a37442f586471582066440a8547162a026465c4b1587ee2c5458c8d930d8e342a6e8c39b131637444c8500193ea27ec2d28dd1902a18546e84d6f8b461eb4800900b0b664064589c5df0b46176c31f85eb0c8e2c4c04c83cb200a0c342d185d90e323f642e7837d071e2bca589c5cb0b462c4c0cc8d6f1c5940663d685df0b46176438c898b202b16cc2e790138a1e2312805c5df0f5a17ac3238b1b13262cec04c900583322054801c2070a8e09242b050018b461eb42ef894f13ce27f44fa8099095a20542ed858d0a8e152431f865f13ee0f2c675830d13b6158427e83931ff308dc06982549e5314c47fe4b1f84b209ba10ac3130a62169c2ed858d1b5618fc32f83cb04021df20cdc215000e066c58f8f291eca0ec41fd8bef1c1e2cb44d38b670a7202642ee8ff89e53001c10a819b163e0fdc1cd8f289ff7169c0cc83131fba0f2c13986310af2175a794c81f01fa169c4af8f2901323fec2ee85eb0bb620a4324863f027e32741e5831314aa098c791860716dd3fee07e85a716be06641898fdd04e93ca640f8b23165e066470bc5dd130b3ca42f5495f903e03f42d38985133626a418985dd1fba176c64e864112be10b42038cde963f169c1cd892d13de254c29c8e171f75066e10a83f7000e066c58f8f6507620fec5f78fcf0bbe169c1cd8e0f165614c42eb863b1ff6268e4d58cb513452cae2ef89871662))) (q (q (ReplayFast.packedGroup 6 0xfdc16884150bce0e6c40a88130a8e077c163852b02fd188e57a82630b52122c2d782d1082a177c2f3809307361f543948625196a2b542e38fd50b420ec425484b901722f0401983c703be188a342c5a915b61a0668f8e2d0a1e242a330c3c7043d05fe0bf87748cbb001c245869f082a120c0a5865d139e0fdc168853f07362054409854715d2077c5df8df7058e164c2ce826905e5197600383f7082a337a318c3c70c47087c291c48b082a103602b805307e90f9e07b8436856b125436f873d17363d3c09f865c818714ec7b2409b8b521d92003c09b158a001c291840d0a7a0f9c15a80c3081a148c04d85a90736188c2a388151581188e29e8bee87cf0f9c20640c38136103429e8523000e030c4fa85a51e5a0e6c3638c090612188c7938d928c47026c4fa89f70b4a0e6c38189fc8c3f14ec5f7440d800e06dc065852301920ed418383090c3e0bb479680310c4607d43638605058e164c206462387f6185429f855c8c3f16ac2f382630b861682161c2c303e9148e04d80070736148c29d8abf1592125431180c30c3e25ac56185330921188e29d8f2d073606dc55983fb0a623f3c2488ac28c3f14ec79684b11f9e12241fd83211811183629884908a9f117c7ec45238136001c1cd854f0a5e12b455f8ac9158e12542488ac30a46151c30645238a463e24773460d800e3cb42ac456984c60b3a1d4c093019603241d4803305da09ac16345598b8a26fa2a7c09b158115362e282f2892332d47c4825e815314ec054442b8332065c460440d860e11321f3c53d01850bc67898cf68137001c04d86050a7e14f4178431581fa2dea179c1c109fd0bc60db80cb01920ed4017803103ea025a161c4b51e3d0976324825c856b3d9460483fb17dd097e2a485b90c1d09762b9826e8137001c04d82c304ba3d9460483fb17de274c7078ae284bb026c1cd80070db60b0c20680fd0a9e0ad43638c09006200bc00f81ab02121b1c60482fb05e2177407e8f2d15ae25c42d38537033216346f98df11bde37d479f86d507ce017c18a82730afe097c12e842b0a9a1acc17942b58b4e0e6c15a89a716ba14dc78142b581fa0e6c2a782b50bba169c2488b8d1329153e2d38b5516be26a42f08491833214dc4c2440d8b4e0e6c501892d142e282c4a985371c150b0e04d80070bce0b4406189dd09221ff457142b5971a2d2a054cf651eaa302204dc0a90186026c2ef85a7000e3cb41cd82b505863d9460480cb01920fec3638f551f9e17ec20689730a661ca47a28625196a1ffc5a8440d81fa177c2d38b57135610242998a990b1a077c79f8097193a20ac52f42c3856a02a4061809b000e0b0c2d3839b0a9e38cc1cd86630819153e07e85df0b4e17ec30a840d0a5e36ac2c6872903be3cfc7a2854f033209cc12b8f23027e1eac568454f8ffe265a206c5df0b4e26745a685331c150b0e15a80a90186026c0038f2d07360b0c6858f2d16c21b1c58a8c08858703f42ef85a70bf618544d587710a66077c2c68f3f193a297c415824c856b383c04d424d84c63c8c78d8150832314cc4b740a9800e06dc1da80cb006200bc05481f5019202e4065809701e717ec7f340a9800e0ed417d8309005e00c40db80c90196026c0128f2d07360b4404b81df015206445cb8209087a03cc4098ad8832303f41cd861503220b0c384853115de2cc45c88b1c8323204c2d38b250ee231c45a640a9836e0ed401780c901960b4404b82fb06120e6c24485cb03be204c22d8f468137001c04d80a90186177c2d3839b042a1ca47a286250322093440a85470aba185450c87ff14090646796839b1eca30241fd86c71f9e286465a8a10815306dc1da802f07f6032406585a71e5a179c1cd80a9032212f440981df012e181c1688558832306dc1da840d07f6177c796839b0e520ad43128190881b3d943638a0c856b0ed40178031036e0fec06480cb1e5a0e6c168809703be3b943328bef1a6e284204dc5df0b4e001c1cd809b0a5e36ac40a872903be151c7a282b508171ffc4e643c98b26167427a42b5940e1eac2ae813f0bf63c8c1318b6884072e7404bc151012d026e2ef85a7000e3cb41cd8203018608543948f450c4a09347b28c0907f63f3c04d8cb50ffe280204dcf6518123d542fc85cb1e5a179c0498a1316d220ac04d424d93fe1ffc50742158a662522101c39b1e5a06dc06580c907f60ed401780a9076a0bec18483071e5a0e6c24485df0b4e1ca43128a0f196a1bbc504419193e627ac65a8fcf13d902a60a885a70a622b344a689f313d23f3c16889ed0cc2077c04bc6f50595001e04b80070a7a14ec054853f0a5a0e6c0c88203168a2c5c2ee898f01322cdc0cc85a90bae18c41e484a3034a36d2102c5470ac1080e10181910bbe16a400380970a7614b41cd8ac1040a0664126853d156508162ef85a90a7a0fdc29d853f0c0a14b41cd8993132217646d58815131a1a640ef85471b2613f4306859d035e256c16382590b7615a2101c191012e001c2ef85a90a7a14ec29f852d0736081410a81990406093604c85d7102a0934801420387ee0e6c1018b1a842b14b429f853b0a7a08142ef85a91326176438c9014840b0fdc1cd8b3b1316080e2d98b128323001c29f853d012e0fdc29d852d073624b44fc89fd13ea06444fd853b13ea16944fc839b1f95064625685a5129e) (ReplayFast.packedGroup 6 0x15c409f87c90c250b0e2d4853d07362054409854703be0b0c20b84191812032c05c80c9012e17ec12a856285870e6c40981df0b5220542a385df0a5e175c31d858d0cbe00942d780930e22233c186833305f61d446048199019603245ce89a305860ea2467c48f0869230664e8a528e230e6c40981df0b5220542a3852f0bbe163432f8711061a1d443cdc199032e2332388c48f0a7a0fd412685fb07be1c442b1411182fe001c29e854f02211e6621a877986621de2088c00701e605fc0548ad881e705fc079879b022212b429782d1076a00bc0db80c90196168c1cd87d4822305fc08880f3036e0ed4017879b05a20324065809705e614fc1da82fb005e00c43cc8d37139d1e660ef85a307361e640ef853f073631aa3cdc17f0efa03ce0bf80f3005a00c460480cb01921e6c16881f1012d22be2868b328f3705fc079803118120fec06480cb005a001c08885a3073602a40cd89cf095a2e743ea40f3800e05fc29e80f3169214f42478093004a2fdc76d879b0ef210d23cdc53d091e024c0128bf71db60b4419883f5049a0ea4457424d84c609340728f228d173c8c164823f03e903ce003811102fe168c1cd80a9139e2054409854703be03cc34584170f3630243cfc0cb169d1a2e00380250f3e0ccc17d8c09173a0ea2079c39b000e04440bf80a9139e204c0ef85a3102a14f4012868b082e10643cd8c09049a0b8405c80f28d17098c2a3848f086a0ccc3f6868a8e7b168c39e482984b232b2411c5a312351ffe28688fc8d67167c20c879b10460b32161c5e7005a09a47c282c70b8e0bb2088c5a302fe0e6c161852f095a04440db83b50196032401786b305a21f5604b81df17811ace0bf81110ef91a2e5ce8f228d03168c5154111800e0b0c0bf84ad0a5e168c2ef839b1782176c0ef86430d660b4434085b30222240424a8b9b0d1604fc3e4c2d505951a062d186808d670e6c2d188150a8e177c297858d0cbe12b4209879f061a0c9426286b309951e7e247853d07be0fd40268beb01451e6e2cf841708321e7c16742c382fe001c16181b7076a1e6c29f82fb060e0fec3d5ca8f086915ee2bd8ef28a9b3f542a6479b85861df61da8031036e032c0fa802f019202e404b860501e50b0e003853d0586153e5a4854f1e0e1de6168853d05f60f3c604821f019603247d580968a9f14f42478bf705a20094049833107be3ebc10c819f1db610d2161c0071e5a0e6c0548adb03220b0c192838e8587168c2ef85d70c7632d42ec873b05863b9c2d984950a9e2bf23b2c2630ee90b0e2a3855915a902a6247853d01520cc47b285fb07be302406580b901920b0c051801b012d082e79f865f04e6082c26546c18916105421a865705f614ae02a833c82ff001c2458fe102fe14ac3bc89d50efa1b042d4839b0eca2aea3bec5a907ee14ec1cd8f6507620fec7e78b2b0ecb14c43b28ade8ef3001c384817e8ecb177c7fe8ae68e7b3f642c685731c6114ae0bf80070a561c2619886f5882a122c21a46618a763392295c007082a122c7f0848302fe04fc2ef852b0cc21bd236dc19f0db51bd62d1853b091610542c68f3f0dea3d941d884350cae0cdc07b8f1504ea12d4381c18d092d1bd62d185db0c7a163479f853b0916105416884350cae0cdc17d80f7076209d40b08f15031a025436dc1f1043d198600384150916120c29d85310a661f244b482d1086a0cdc17d87ed0762067c0f880b90cc114ae003841509163f8424185a302fe04fc179852a8d8314ec360452b8a76177c1cd85db0e5218f431f86250a56275c65a89d10d833bfc0cf8d368cbb12d40cf849685e714c44e4417f800e05fc17989d50cba122c20a852f0b52177c4b981990b1a197c5dc87508cbb0bcc56c46238b8a3e12179c17f000e188c17984151ec2064432e85a3091610542ef858d0cbe10d41868cf70ea21ace286819912cd19762ef8aa90b46117c6ab8ada832314bc0c842f382fe188c1cd80070bbe10542458483027e1eb417985a30b1a197c21a830d08561d42179c5a3156a25bc2ed80990c7a18fc179462382fe001c20a848b0906188c7b089c7139e14342d1845f1825188e0cd85a3027e177c1cd85db0c7a18fc295c9c912920264179c3cb02c2082e18680f707e905fe105817f0756001c24584150906052c049839b13aa16a456c87e105e5082e0bf83ab0a7e001c24584150906052c105852b05a2188c2d18093073614bc40a85470cba15242b0825316da2f8c03384fd0fb11976168853f01261f94359879b0c63098c17082c68c4714fc09f80930faa2db410e8095079e3d841fa8903155203dc5c38ede8a570eac29f82d101261e1c61889d7139e2db42d984ad0432063465188d485e72db4102881482ff14fc003848b082a3f842ef839b0cba16a40bf87f715ce2b642568bc10b1a20540ef8f3f0cbe15246f58adf0ea20bcc1868a3307ea096466642f384c60b4424584150b5e179c2e38fd50b420ec425c80b90c623c520bfc65d000e05fc00385df09162bd431184150906052c1cd82d10a7e2bd435985a907ee177c2c6881510263cfc2a3854903be2efc6fb82c70b26167413482f30a5628ba311c5a90c4628b2359c5a90bbe2b6c51a858d04b23cfc68f826e8d0b0fec2b046238b1a096479f827101ee195a295c3e7193905fe29f868509163f8431182630b52)) (q (ReplayFast.packedGroup 6 0x91e1238556972f0ff41af4b919a2a15825c6c999090d2e1e2c98d2b0ec928e651c845b14810f3620183cc96f7172441b4b69922e100c4904b638b8e290e5a485a091f327946d68a4291cf23e44734b6182da11525aac36d070e35825a8c5c90e29246e2d1879912352d261328b48969f046409a4b4b816e02e42ab4b4984ce00ca5a2c5570ac123e616b88f8967b09140e1489b88b6226a599c50912852cae53782d714652c8e2528e94964339ac72a81cd1ac92ba657489d2963b359c74681d11cd92c6e66e8b158b92107c13385a0961b141c46b4813961a116c40942a59f2e12740b582a4823b047409a4b138b923d6a53bc5a914ed1fd63fa8a4e96232c445578459158d2c4622d87d4961b2c4422c8b46960709b43574afd94ca0b5c5144afb824e2f7a57ac49515a12bbe07380e90b412a6e54d8e6103aa3562566c41d06152ade64a8fa09537074c0ee8d4a953339347734a978b8a13da549c4530e1a113253cc0b7016a0bb252ec2b30545296e11c82ec94b3171c27b4a538bba177c5a249bf937e1ca2515c259086e287e07b873c815302a42634a178b8a168450ac4b71f051d4629e832507a9197e29785df0b4a06642c68f3f0cbe1d42509c31f07e9282e2bf846a941314dc50447378b661cda504c5a503321634265c65f1e7e09d413780f70afa132c1fa46c980ae1b22503c359071d280e29e83de934f14dc29789a69403143c47647518ea2109c13a49ff84d61a2a4fec57108d5132e18684ca93f314f43fe49f58bce310434543b785520eda178c5df05e127be0ca884293db377464947a78bae12b43d3481f8362139224fcb1f032624d21e2c49f07891eb63d6881e8cdb1144336845293d3091468749e78912015c0d149e18b46366a4eec3f9036d276e20e85a0937f3d1423549a999ba12221f8c2a907e120de791883705910f2e10083ca9347176439d860e933717742ef8b6693330fe41d8497f896225fa4cbc5c519a126563288993848a07024c7c359072d263612c873c8db705ec36d49898962118a4bfc3590ca1259e29d8efe92bf14ec24b49538b6e1c847b9494d929a14e4298898e929b2c5c299897e8efb25343be895292b71024235495182420a924a7c4091dd1230600e8031067522be2d68c80913f1c24324826f0af215cc48d48158812319a409c45f15f51fd622c8a408fab117c55247c9913e116445847ab8eca0b1a3ccc5b30b6e16d452c47918b4634023bec53913dd1de616482cb01221d923b8c08f01220b2a3b2c26904d600ca39ec5a91e211c462f085df159d1c263918a788db708d40fa46c786620bec1d846b39e9a09c232dc5ad0bce09a425a85a08c47188c29885331311188e4d48539165d16fe2df85310a66261a2dfc9a70a722cb22bdc4b50962346a2a7c5411f8d153678781a2899b064c58f44698b6e3f621e3c2fb07690afe2d985b714b905fe39e856d0af232b2088ceed0e3215f469a40a98ae63772012c17f004a06dc1fd80a9076a0bec18380070a7e1eaa054c02502fe1df2012c17f018a001c29e848f022202a415f8a1514161a7c1e3895317ee2d240128798878f14dc37989e10a1a117c6428a16857f001c0bf82bf0a7a153a15fc5a901520314003817f02223cb415f8b5516be0f1c4d485e10b1a066479f8b1f08d2297215fcf2d0bba0afc4d38b5d033214dc04d8a5b08d3104c66f42bf88260afc22f8f6115590afe2d486f3057d0ea607b8bbc815314f40bf8007091e0cc40548bf7086a009601280930d6607c476d417f800e0ea420a817f0752001c20a8f61074e3ca21e3c9a90a6e2d7a1d4c0c513a6001c1d483c705a20fdc24584151fc2195c21a805505f60ec40658f1503e22a4a1e3c007018a10542458483027e0ea47f083c7103e195c07b846902c22ae404c897088d316a432d86451e7e17ac2bc8270878f122c049853b0dea0bec195833707621fd401980b9078e11a416886da88d31bd4195830d0b522ae44b88aad15ca100c2ee8ce2883314ec23343a9818a001c20a848b09063d843fa83ab075a3f842f380930e120ea419983cf006609a420c846912a6285c5058a150d3e278429b88ae88d30c343fa84150b5e024c57284690c462b8c22f8b03160e25ec29b879088d31774266824d08d22d744d38a5b058714dc16144cd8bba11a45ae89a7161a2d8c29b8199099911a62d482be883314f40a582d116da2a6c10e43a98dea001a15fcad712e22ab429b8d6e81e7179c3b240c5818a001c0798f2d02222c541da41118b5e14f4247811118120c1c50f40f3800e105406280f302ff0fdc6ce41118c2a2a5c36340f3800e031420a848b090616bc30a85e70a7a182415f8f611fc21bd419984150b5e024c6d080f30b7e3e12079c4151e5103160bf8111076a0c241838031036e0fec06580f31e5a001c2d7839b018a28144f88a190a621254248854d142103160bf8111036e0ea416885a9076a00bc06480cb01e60e6c04b81df0832204c3fb80c50ee22c943ea84950af510660bf8111036e0fec1d480c9076a00bc06582d1012e14fc17d8309060e001c21e82090ac617e421a43a982fe1df4088c0f302222752161c199013509362e384b90b410446003848f0a7a03cc0bf85df0736044429782c305a22d24359877907ea03dc12685a90b1a1ca479f8f4511822b9c24a84691736) (q (ReplayFast.packedGroup 6 0x345a45bc381070e0dd467688b719f52ce622883fd08a52cd61b78d028afb34d42be84c895f30d542294af387ca0d32508c5b718b22c7a506c2ad19ad243e090813491af15f413748b180c6129468b48758b0616242294411916203f443a40a98a6e02a200ac411002922de02b86b090370f3c1a04819804a1202178c52f05e11d762fa85fd0aba3de43ae85830b123c2406683ff08991ac62d685af0d61202608f81348ebb160c2c48dde8e8f346c17240638eba1d1c404845d0eba16b440c80fd11be018c28088e0903303f446b48098e8e1d742d580fd11c51d1e3ae87470a0a143c28888191012206c031c5830b0e0d6427a8589089a1004229816b09f617d42fe8555202a018a40dc5ab116d20263ae85050a1e144440c85ab103617d42fe855d0b0e3ce44c7855300ee202240dc0fd142120262c385830b120d6422984f509f6048408f8808903316ac07e89e29013155465d47478eba16b42d5874701fa28323a3c45b0eb9018e03185af019a32ec09087468ebb16b42c385830bea16ac2d785fd0b121d7440c880b167220242848513166a2bcc7d890189033161c2c185f50b5616bc2fe85890a0a143c2888b3f1032206c80d8af88ebb16b42c385830bea16ac2d785fd0b121d74491875f12521434280890f124a406e1ac901988a613d4226816b0802155406690158ace034c1cb4fb18b5a16bc57983591669207e0cb8ab68b7b16f440f498193023ec42af4cbd8bbe12b465e4307860e11e46044e918e8a398e7c38480815306640544e5183e20b32371c01d0dc502ae02680aa9c933a445de4df5832e02a26a8c543092d35166fa803299f3059c67c41d7891a12020e8c1d11aa235120e8c1d703a2073472841d79c92075c731501382f21cd2807c413201717240908452a00f16bc2f2848b0c11401624a8ee6a007180c303821c814f0114053500197ee0bec007469d88262ef434e84349ff7104c5d8495388b6254a748c0550869398616b82610571393e2a084669c6b039407484829b3f057c6cf4ae19d22138473240878112021c71a4a2f95c229ac16b8a2e9c4305e414b8c2285eb00f417a83bf1c4201c24fec24103f5072e4fe8e571d1a072c73649fd93fa07640e78e6093fb393c0e98e428c1f12547718f4513fa183a7bec30f1ef93fde2d385d88f0b1e143dd4de99b22056c6f44d9f82b2367a7f8c93711c606644664fed832606545064947928e26cc0c9895c928f065c0ca89469fd301242a6482f905e1e040cc87a0997732ec0664fe7807601b27ecc1c703860a4c7ae4fd7805a040a7eac02b06791a7607180550d390d26230815085ef0bdc1f583489f97006c7e54fd384c20aea7e7c167029d3f2e017833c960700c40178b029f8f01240d481a31f77150c244423d830208f40e04faf81c63f4c0944f998f2a012405b8fb69e57011c7954f8b808e041a7c4cb3508b62d62231c309090e120c23182fb13310a1e02d805d050d260612281c68ad703dc2b54111824204ea054c1110ade02a2088c1110b9d230e4c088c293070f8c20249819b4e261c284850f0a26260c4c089751f0b0d642e284b10cc2259c197900f09f53e0e25b835b09f53dee2da85490c1d0c262cd8483090e0c244cc4f658b3e164c2284f5b88b6218a7acc41f08a5301e2d18c06985b015c62047a78b4a1e9a596c0630ef203ac01944e389c6137c75347e58fee2d743f0c53516591af635e86968fbb3d740e247d987d60bdc1a3474b89163e2a060c1bb00723e6200bc5c10fb21f8422d8021002e17243ee810301821d2a3eec06300c20ab409d47d98fb217043f047d9985a16c42e887171dc617143ec87e504be1f727abc0fd19393d5612d82ba99d3138c6744f47865638da794c10902693c9e2ce858f05453c7e24584809e3714ec788c32b19c93c0e2788b3c8ea3123c3a84e818a8a3a0267bc52f19ed2e862a08ba08cbb150c32e4a9f8bba2a7a34fc5a90d3d3ba6796800e997b16a47bd43d98bbe32f2004c05b00110f5e1ec860307ad3b960248f529dbf03f48164e5580aa0cea726cf570ab938ce22d845f15ed38c624a866687bb023404983dc9c5b023c04984869c2f20cc1ea4e0b824a356a703c12508a62e5c2284df7824a0a8a6facb4916a137ce0908bb10b3e2f6a6f8c35d1bdf154c3284ddd86621222053c0cf014d37462598323091136de2ce858f054136d627785a09b5710242164da182da0baa51cc5c709f51fd651c87f499fb33f410e4a438b8e3b6c5214d9d876a003a6cdce2f19fa13da6c9c9c103f533f62aa81fa83e707cc67e4d83896a257a6b7c11b01e935961318b1293b717244ed4d599696158a6abc21f044209440fd4d378a122aaa695ce571b92080473e4281a00e0a0254fc5e30bbe2a7a691c5e3138929fe29c853314fd347e29c853315711c562e287149a37023c0488f229a172d2c2b04c4181263102680c49d0df233e60b682c899d717ec2af4ccd818e03245a24c818bca3202651cf73139932561409007001d324e09882b2991b02cc05e8254990b0a7c4a882b299032d24638c41b19f131ae02b848898cf3db438749e78b3a05f44f3416382c603ac09447a3805a1e8a620c2fb0065306e2d18c84982708fc0fd4bf7981a003a5f7c307075d28e622f8a3897c705ac09a4bc18b5236da5dfc12116262f6c5dcc2430385) (ReplayFast.packedGroup 6 0x1aae2d5864f055a09dc31780e501c603ac6298063185e1aac7f346ad98921ab4612464f81d618bc07185ad1f56318c60f80d70c9e1ef2317c5ab0c5e0acc3cb8cd28f833c0c2ae47bd80c63f9a317c79701d616b47d580d718ee00ec3dd8277023230bc0878f170c5e018c03881db1a411eee2d589308f2f03ac0348021004e160c2c488b10f26202408d8b3916d91e4e2d582b317e50db642180fd109d045e4588bf281d7094c00d879700fa1e4c01080270b0e160c2fa82510a7e15740758553019a33442fa855d022e160c2c484f108a503ae128825300361e4c3cb802d0b06162c0e180eb0f0a0464151870506d903ae2d68fab01d60d2e63981f7894a31da075c251005a070c3dd853f04a6006c3c9879703ee0d2c2c1858b01d60a8c38287bd09c232443dfc8b117d91ef667f88b117f50d2e2d582ad198e138464341f7805a070c2fa855d0042009c2c1858907fe033408f845102da0d2c0b386cd183e321c6608c4302e6073c0fb47bb84a200b40e185f50a7e094c00d87930f2e157403e85ad1f56008401385830b121ef41ff838d019a047c228834b0d9a318c66284c10f751ef6129801b0f261e5c43a80eb82ae04bc0758c4302b22fca3ddc5ad0b5616bc4998f89039e32423cbc797173d1ee65d188b116ed1e762d582ad171d1e5e2528ba28f273edc3c5434b8042009c2c585f50b123c240b5816701e9018e129836106961e5c0318d1719da33ec1ba8691173d0ce66278c4d043d018e3ce81ff00c61e5c1a583610bfe16b430085f50b5e094c128853f0aba2e7c67688b706721ac410f879307b51ede1598bda8f3b0d2c68b47978f2e0dfc1c08d208f2f0d2c0318b9e8f1716ac1598b8e8f0b16ac506476b8062007c3c5406386c2094c03e804700960db43b58bf900c633c23b5c36104a601f4023836d06fa01f402384f90ecf2f4c0af8c0486db302c4588d2086970d2c1bc83771a410d2e1b0834b09f20db43588cf5070e2e52358c0510d610db659a836d070e2e621a5c5f50a7e15741b085ff0b5a162c30085af04a609443b583390ece0f6c10f834b05f60fec1d2833f003a1e140fd47938b0e160c2c5860100ce0ffc17c86b1019a345400e8d9b0f0b33e4012476b99ea0e0c67847678bfe16b42d7833900ae0f6c17d833e802330840048011068d1d863b08e571cda07346b347618ec207540e78d3e8ec3390c0ed8d4a859b0b340b282c68ebf2a6c58e447382ce11cc7c6475b81fa21da3acc9e703491d4e0e781d51a8d077624e8c61019907460e8875303ba34ea3abc8d50856240a3a9c1d103b2076c0e78d488ea316a467143b78b860eda385c0d30d23012c03e462581fa203439e41ff83fe07f43de8625003200a481887da83ff1d5c3f187bd0c4a07fc289870b0ea61a443ac87c08d231d642f085a30f6e1efc3a886610f720c3419585310bb619043484759817a02ec80e82ed20291d4e00c802903461d4a385c7e30a2618943de87590fbe14c438547598f7a07fc3f186250bc2168c3ac883512ce3bdc3ce475983fe1f8c28985e10b461ca47a286250f7a050c3ac87db0f8e3c6c3e94759929e1c2a312c7e30a121ef43b381ff0a0e1d64814875b073e14c42f085a30e52189465a876a8eab104c68247518f6e153c3df470b8f961f6c2a787c68d231eec3c28daa83ff009c00c81ff02121f8c3a6870b0e9a07fc07b87930d221fe43f185a3104a177c2988751031a26123a8c53b0e9a1f8c4b3846710420cac3aa46918fc6024c1ee8751103a14343f741ff83fe1f8c348870b903a143c3b0469183fe1e4c3f186910e162f3c22f87ee8e170234047870a8d231f8c2d188250d22201a3aac5070fdd07fe3aa81ff0f111a4607e8d9483ff07fc3f1874d1c1e1f8c3af8509102107fe3f1874d0b96168c00c802912ce06343cb81a30bbe023404787e903fe365428e80fd1b3e1a44156901d0f751e5e3f1874d1c1e205a3aac74d0fc620143aa80fd10151d563f187550f2d201641681ff0fd21d343f1851d0a3e2014405c80b0a1e1d7a402c5df0b46024c0478ff70bb61cec3208c61083612341d984931dce201441883131ed137960498091011e0b2c16786070b3e121a6d4c0fd0e790f762a083dc905b1f8c416850f0ecd1ef681787e28eab143c3aa470b9b5237a20ffc093011a023c0ff870b0f7936563de87e9017e02f4046808f0bbe147c28e8d950b1a3cfc13a818d12ce155a3dec093011a023c0ff8de487bb123c19883dc8eef1ef43dc839f0f811d4e3f187530a1e14243bb89670ef540c60d18966a05f1f5c2878756a0570cac39350298126023419383d6a04f14f42ae502584563f42811c0370a2e01c430d86329bb717ec3314c999932376a720c5f91e8507760ea81dd03b639027cec08d0032024401482171f3a06a2810c3bd069d407e1318d1aa03b0244047826305993bde0c686909b173bdc6c54f9d811a02442a18f9ca03702ec1764f9d85a208723f1cda70fc534f62c98f9c9a7734f469d50198bf2198a80ac091011e0b441654fcf88360eca323c5410c8d3ec630385fb0c0a0c9c1ef84671f3e1db27a5c48f06623d2c5d04f798bbe14c42ec4f39805e10843a28fcf090137d62878df49cf30b446ef81f10f55377e019814d0ef134d62a183371cf1340e10f8cbb81a2029262cc4b5033e2e8259acba9166a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c72d47db8fb61f7c0e684a31ce91f7e2518d7c8fb735cc73847c98aea3bb23e0c5f907bd1efe25b835b09e91ef614481bd1f8640045a88306856f3a6473e82b71c751e761ef83db0f2f0bec60447938ada1e4237bc02f0ded1e2e22d88ac80cb019431c476b88261fc23b3c0fd0db210ba3b1c5391f691d6e29c8eea864b0c9479d47058a8610f2365c58f0b222eb2361cf4d0ccd1af60f08e608a4f149c4b346b58bf217dc1ea46b18b3a163c14f46ad81ca054234bc879112e0b5c441464f87ae1514796848d07bd192e05b81c08c7305e4183400b8a3e002a31bc2351b090dae11e904b043d00467ae81c2801b012c7db400987ca0dac004800d002100261b580088c6730241d8848d090518be0fd836503e913ce27584f30b4118762748db484670fa4119861c868f13741a6400980120d1a000c1d50462000230cc16916c1182e03080d301991546044822b0c390c1e3578c1c836b36442528d8e801708b42a8400587f20c1a000c4df000a000400581b48b0f3f8c1a644058f92117c44d434b88b62b0219ccd9f19650c0651682d714d10b365958ae6858b2cac22d8afc84f72b2422d8ae683ef106c22841b985a20b320cec0070cf1062e56380fd13a903ae7ad886880c71d6c459404596922f6a020c12719e500e643180fd10b9008e361864e800f001c07585af004609dc3ce80450b56008c13b82ad17e622c43dd402381d6008c01c80630b5e3e2c0204063804600e4129806302ae045e08b8cd282eb0d5c6f74063804600e407585af026e011602381088073001c3c580630275008e01180eb0b0618042fa85ab0b1214fc15982ad052200e409a8045067206f43e08452808b16bc31c40398e0a008c2d582ad052205d45f0828d17ea019407585830b12094c29f845108a6044c1fe864b06963fac0b38be502b62ebc106804500722fc40b886bc82eb1c142d58023055a0a34148806503fa22c4617876719c203640dd820d0426192c6548c771fd605d434b8c531a26128c03686cb1a3900ee2d681ea8047001c0118b851922321c38287be8047008c01d8063800e1e2c090879c8077008c1298157008204bc5f9802304a6055c020812f007501062d582b30081008e43a8023000e160c2c585ab0b5e094c29f806700c60acc15682a7033a2dcc0af8b7718da17d42c4818b0ab906762c585830b56008c03182ad054e0acc3828767116217d4033858904a614fc2ae8c0b03fe062e3788bb0804721d4011806399a6129466740238b16161c109820d0316160c2fa85ab0a7e0ab4153855d0a7e001c109802300ce083407583ff0696059401c8b7917122ea45be81cf0d6900e6033808d0bfe011427c838d00660c041ea873080472e043828c7711622fa2003c0390b560ab40ce828f051a09dc003820d004603ac0318fe70c523f247dc81b9039a05040898c18837316bc60a81bb0c722fb20cec5ab00720ab41598007041a008c03480eb0b5e06740dc8639026906e613b812d05222fc45fa8bed045609ea0cec5ab00720ab4159806901ee243a036c089204901ae00e80a480831e4c01dc8b119a500e6011803903b6335a01cc023000e083464d81750076094c0fe806b0c5618cc3058619033a01b41dc8041198a00e46658ccf07c610141b0836f0d62331a036c739198a01062608cd6800f008c01d806300da18a47e48007178601045d788b117a501062d582ad04ee07dc09681131765001e1628063004600ec036862b0c6e03ac0fe81b900820ee41de86ad00c607f431782c5004600ec036862b0c6e01043148fc901d616ac2d782ad04ee057c0038109025a01540898c24800f018c0fe82c503720ef41dc8023007601b43158637008203ac2ff85af0b122fe40038bfe8d5b17fc2d78589198a332c003c2fb000d18be2d7810502be1e4a162c06301d616bc0fe862f0212007c02a8bd103720ee42ff85af0b12001c162462f9806057c5e842c599da0efc68441f78b560acc5e14007876226641da80c9000e053c241403d8b560b1201cc0510b5a16bc317402380c600f42d685af04a207f40118c7319da40fc104805717a21dac72281b8804700f407585af03ee1ab40118bc902be3e4c5fc40238b5a015c0d480230b5e08243b58341077203ac0fe8f9303722ebc01c806d0c6618643b18159176d1d8e251840517aa1b2e1f0816706951ab62d78c691776057c5f486ab80aa0422317c2fb103507de10981f6807b00f4317821318e60dec0368fff0d961aac3278c6e8d57084c63980eb0b5e128c63c83f90d5606dc05081090ec62fa40ac8c388d5711f461c85af02b22fa431cc04d021118be01e830d01d617fc2d7853f07be18bc5e88bbb06f608243b5806d0c6618642518bd50c7210043278bcd075e11f45db81591f262eba327c3bb130518e65ee83e9133210141dd8bcc8c5f03ac0fe8063007a18bc63980410c723ffc036462f807a16bc036862b02be18dc7c980411805001611881d500090d2e2d6860104a614fc5b683a5011a31fa075c5ad1f560d2c2d785ad0d5a006c017833f0c5e16ac3278361055a09dc07180eb01ae1aac7f386291f92043c2528c2a8d5b03ac01d85ab0c9e0ab413b862f01ca038c3cb86ad03b633d23cbc5ab0c9e0ab413b862f01c603ac06b85ad0b5e1aac1bf8fe70c523f240878c3303b61304491845b126d) (ReplayFast.packedGroup 6 0x16a42ee858d1e7e2a3432b44a78bba369c15f81fd126111a679f88868043181c20d80210906124c15f85a30bba176439d8ee70a8e126c24c8e2d17e21d0a0fbcf5d12a1008616882bf0836181c71681f70926126424d814f0042253c2d184690bba176439d8ee70a8e1d0a234c2d103ee3e1c6d38469138a195c26b4469929e168c16881f70936053c06b847d1f0e124c396813f1b4e0afc2f187291fea275c53b8f5504561f9c2d185d90dd2195c13d88b108d2375c25387231c21253e6d38ae705a207dc7c38da7057e07f432b85dd12632f042c68f3f1e02221e0c5902d13a907de168872d03ed1a4e50c8aa1168e178c34947a7910e288c3d38f54910f3c043358ae68e8717ec3028742907f23fc0cb8ac09067167441a480984b6065c4f6469381fa1a4a0f3c51b03cd0afe15f849b0836181c2fd8bf1093238b43028b6d0acd1fd66d382b28e872db42af47039676283a361cac30a922b1215fc2bf0836181c1688b6f0e5a33ca359cab31fb62722333c8b116fe062a26bca8b1c1e2a821e7c0fd110d0afe15f894f05a207f41e784d70ccd113e22789d28ccf298c53289bb01fa369c7d88f0116223a7226bc4d7079e0b4430382e7057e253c30286b305ae199c6d38fb10e05199e16b8ab31392199c07e84930d8640b2381c2ad16223a5a359cabd13ae22c45648da71f622b9c4098e9c8cdf046c6ad466796de04fc396866f1e0a1c0a26bc9ad129e0afc1e78a27145203f46d38fb114661fd474e444f81fa2a1a1e7cc31089e181c16882bf08360f3c24184930e860964333852f158a29b407e82d709ad199e12c830117e6135e3598666879f113c1e784d70e8728b42978a308e470f8c7e844d785a2135c360ca690a5e29b226bc5bb027e17ec16b866b0c9a1d0c3088547204d113e56d852f15c90f3e4a78abd129e0afc1688607144e2acc4e48a6304b203f416b82710d1a3b8c7fa86670cd6124c6ff42bf8836181c16885fb0d821bcc15f8bbd09ae1f8c1d38832857f1b0477c8723089e17cc300860705a21b043798bcd057e0f3c2e48c050836202421a8b891f52039c27982a29013302c15f4723857e0b4430386c10de62f3433e8722889f17cc300860705a21b043798bcd057e0acc1e7c41b177a2ffc80787e3049a20ca15fc2ad0d82181c1688c0510120b9c5e686f308362ef421a844f01ee0f3c7c38c51060214bc4e98aad12620afc22f8cad195620fa498cb2b16cd202620d8e911df11c8e1af8c0a8d83106c16886070d82195c3f180f70bf61c9c18d8663180a253c1688abb14c6253c4e48ab5205a1924391894f083614bc58c899919722ca2360cc0505a2181c360841b0fc620247e583f489af170449884d69817195c20d85c9201e114c0718b88980b181c37a8323180a19745ff4c058c0e0b4437a83310646106c32b8b890fc6266471a4c03856620d25ffc41b1c5a2fee5de8bf997a6005e00b8d8c97cb1ce410b444f88362dbc396844e929f2f941dc894f0932106c3038e2d17e2126c5b685fb101d2fd629889d283bb2fc40ee4bf381fa2b0259dce0f16750c061808ada97e3005c6c34bed9c1e2cda5f2c5350a622b5a4a7c41b0c0e0b445b7894f09012f8630382d10bf62dbc71a872d171208bc22a838d103a04ea5eec5930b1616642cf8f8097ab16742c985990b3e31146cd48099012121a5e9c0ff020200ca5e8c7711e8113962dc84e48eab16bc3aa4bcd875a3ce240fc50f103d1efe2e287be9427123c5094bc982563caa5e1c12b1f5d2eee01b8070976f17147c14b7189162dc25d9c0611dc907ce0bd81f288df17842374baf87f234025d6c53f1aad27b629789ec8557185415542a588020a9244fc5a9113d1c262d187089753169c7ee4ba38bca31c22bdc4b30af50936132824c944314345104b9f813a3b225ccc1a5035205ec8014b958b4616a45024b8f88263c7c0a84b8b80a63d4a5c4c103020a015437a4b85838a070c13b82231fa12df602882fb079e0cf25bcc165184d287623e8f0c8483090450e4b779cce3a925b9c32707a92d8618680f708712d460e18c4d167312d424b4b359b4e0ab2591c101065a10e258ecc4f058d2a6e0f88f22950b0c6c21a4a0d89622e82505c3590b8a104c22649838b4a140c25585351e263df24a7c72d07ee1152499c3310cc124c634e8452885f03f421748c18b8a114a45bc52f0a6e25c2272c4af0a921392458c0fd159122b625c81fa91370c9c71b487981123e9a43bcb231d2d21d63d18f9290e7114c0718a928b87096c13943f18b860fc241ac2a10546090c00848318b4e2e2a416c5b7104b168c81a4627832e131e2d485d70bd6189c32488d7098d20860d281a90a7e419240ec663055913b62ad84ec90371674133826519ba38da2b2c6f709763cf42b24817864e393a408ccf319be049461b480d9e9e202e39d869b0dba282c15d479787f21e5a404c14f02aa059c2404807805a00c44608647067d201645680fd10e51a861ef848d18120f5a2bac2d7156113162c68575098914960748a848573149435082b88ff3038412382c68fdf14d42988b5e8fc7398c62f47df809a02923d3cb2b14bd1d4e024807e83b714bc3d341cd83b639dc72f81cd1afd076e3a98d5303b6392a3edc7db0fbe1f8c2518d408fc7391c0ea8d428fbf076c0e78d4f094635323edc7db1cba)) (q (ReplayFast.packedGroup 6 0x1ce2335c04f0351199e2ee85e31541192e2d480fd1309190e1fd8b3d1a22108c30e463d87f60ec2307cf05152d170e0488772841712ac0cb820a8b7b16bc37d45b1804a2dc22c2ce29094a389a28ec7e71e0913de325807c8293052424d8b6e899317744c1447585ce1d9441b446d91ea116c47644698a861c8c32e8cdc881f164c2ce84f6878b0f6c7bf83d487830f04592853913390f0629b8535130d0bc64d3899d0a662d7215ec5fb0c0a259c108856684e7063426c420b8a0a13220bfc7f10b362e8207ccef3073e0f12010c0f9004217ec00b866315a103e600b8ddb02fe2b1c303820b20562abc13983311576100c16880f903fa3c040a18021112a03ec5de82ad01fe055471c4273802e376c0bf8ac70c0e1c9a105c0171bb62b64105852f15c5082e00b8ddb02fe2b1c2f080f9002e2b7c255841304e607f4780825b0b52181c2c68deb041505fe2fd8663084a005c01081fd1e02050c0bf895b08d21b7a139cda704e50aee2d282f084e7005c4ea41f78c0e18143ce40f9802e376c4ea80170042376c30281fd0b523c0456885e3028603e40c58ac7081205fc4ad86df0c863cfc36a85c3085a063477f85db09862b620bfcaf515cd03e600b8ddb03fa3c040108ad102861814573817f01f22b8a0bfc1fd1e02178c2d48a770bb61ca4321860f1736147c57140f98a5e14c456c8abb0962377200bc021002e0af40bf80f908be07dc65840fb882603ea0fbc36104b6141c28989051202050c2fd86050ffe3bfc0c68211121609cc2af868d0a8e183a0f3c475205903ee21a900f03ce3fea00bc2bd02fe096c2f180f901f61cf465f886f002e2b042978ac4802f0af407c817f205a1a347fa802104b6178c39e86070c0217cc3938bbd0de6005c1e0840f0a3a2b2c3eb814311220aec16a81f6878340b434a863d0d1a3d1412d85e30e7a16dc656851d15962ad40a1816109420f04236451d8a6a11ae2978ab8881f28b429a8a2681f7008415e817f04b603e430386010be640b43468ff501f6104c81587c50f8e2a9c0a182bb11122ef407f810116ea10d43d38575144903ee65f902d0d1a3fd47a2825b0bc61cf455f814301f50b762d18e1c82ff05fc16882bd01f232fc53241e785f22e5a0bfc02105a20af407c86070c0217cc53385e105ba05fc7608a1a82ff008416880f9057a17cc300860714ce178416e817f0f6a1ec40f38a6b0b6a32b44438883177a03fc0808b750d81079e2f986010c0e0b443d887b5082609341d08bbd086a0154081830d0f4e382c258835914d229b40f38a608743104c5de900f17a60be421a42dd8f6a1ec4209845f177a10d44418a61061a1bcc815831b14c629a45e985351d0a28ac535824d14350af616889bb0042273407c8143057a0b744e5845b19161b444ad42dd90da0af43c487870c0e18042f98413177a10d416e82d503ee26b416b89d683ef040420985c9201e1e9c17c859d03ee2f4a16ec5b113ad0af624a89d684f7116c645422b929e277c28988e081f3272407c84d701f200844e685bd01f227244e589d702861ecc40a41e78b46143417841e380323f5207cc0f70c0e2ef440f80210b7a096c2f1827b0b96168c07e8abf0f9e1f4c514814301f22c4433588ff158614242da85cf0e321a6c36e85d901f70af428e89ed08d903e607e8ac50b7a008407e8abf01f603e423583a1081e15c413d81fd104e050c07c80fb0f9a1f4412d85e30b463d5415e822b03c627b42c2846d0cee1a9c3218ef103ce1d0477382dc8743103c2b881430f9a1f4412d8ac50742209c7aa82bd03c616142a8446b81fa16f40108abf028611ac38c85cb0ccd11ae36e846b13db1254564481f81fa27242de8ac111fe207c56449a98b6a14242e7466b8c0217cc302865d19ca12c458d45bd8c0e0b44335427b8c0e0b4413d866a895f12bc2de466b81ee26ec07e8bbd14c909ee010827701ee172c16886070cd62ef422d8abf04f62bf44f6466b804226a407e89cd028619aa4f6c4950b6119ae2db85d10e321a6c33589d69353181c4d449c98c0e0ea24d4c0f713520b5c5de8ac8938b0ab409b49a99dba1c6434d81591fa5253e2848b0c92630bac11c8d0691630bac6f947238e461222454c02f003e0422253c4a704e9221e12b825904b61dd450d47a7962a1dd408187a71691203640687fe90df2aa4435c52f15592036287851315511ffe3ff89028fcf2e5c6ad47a785f2403a391cb750342119a374c65d1351147628e8ac48db3286c349cf571375019e03383970f8916c60a1880c87df02f45a483ee894f271407e8a8a87df17247de8044879f22a407e886e862b0fbc7e842c5879e21aa15fc6d91915008634985dd03fa0b4415f8da70042172416283150b4616c420d8607094e26ec4d68cc905ae184c4e38657086a124c5f044a78bba106c30384a71456286a349c0210b920b44303841b057e0b144eb8a71146a178c515431595ce177430389d51e02096c1d4873c858b00842e485c50b62369c16882bf03fa0c545e086930bba181c3948ff5058a184c2498b6f027e1e9c7aa891b08b62992162c5dd16560b1448d469393aa278426bc45b139500866d382d1057e008437483158d26275c26b85e3062a2b22374c2d1057e181c0108bbd01ee275c3518a70894f096c2f18a1f0cad00866d382bf03fa00842538f0113aa) (ReplayFast.packedGroup 6 0x18405740ef80c203ba06cc06101b1035e03080d68447018411143a180c20e823c6c06117151d0e030874288d3018423443ef80c20fba23ac06108e91ba603086e88f0f01845bc477980c2206a3b9c061100d1d9603087bc8a4b0184292474180c22852395c061142d1c8e0308810860f0184183470180c230b2022c06100891bee0308e788de301845b146df80c2377a368c06116e91b36030878c8d8301843d546a780c2310234ac06119011a360308b488cab01843b2465380c21de2323c0610c8d190e03087ec8c73018466e43a580c20e922c3c061184d16160308b6c8a830184378450380c23c22066c061019900ce030803289f7018476d44f780c23b8225fcc5b0ae2208a25bc7190d1e3d5a23cc5370a5e25ea210c50f0a02244a1f9c143013236621f2c5dd0bbe2c3a1e4c14d06110d3618f88ce868f06f452c42bd8a7a16f214dc48b0ca90a4e2f0858c80cf17246c4406180c2019a122c24505262d642888b088527142c2828b04848b245c49b85031279090e2ce85930b32167c27d89e9079108ce11f8bdc844f2ea413885790afe1c02111c5ad0bce196c3c641eb8b5e2bbc2188b8a837712d40bc849682bf057c64c41b582b605640da415f82be05646cc40878c062a3a02dc5f1177900ee19f833b0a823bfa004c061009205e401d800900fa13dc3a980b3016e02e461f85c7010e13ac02d82f9169200cc08c87bd01de3ecc022408780c201240bc803b001213dc03e80b3016e30fc04384e9074640340d4805b03d6171c26881a309f2088c39582630375088e030804902f200ec00484f700fa02cc05b8c3f010e13a41d1900d0352016c1908d4483d70c8c52141bb857a33f2043c049001201f405b8c3f02f2021c27b415d88f20fe45f7411385a20b1a045c5c908a6356c2cb859f01dd02260448085011636ea087cedb07e903be4ed8d44801300240bc838f1e06158402d8c4c81b32f4c21c40af884602ba06bc153083a3a0a057c4210065016e02481a909623f1a004c05b00923edc05b8c3f02f2035c024805b1f6e02dc61f800900c205e40ff8f99015e07942e3900d00762c5431c40d7896206a2057c2670d81016e0bc805b097e01b659e856080b701240bc8061001207fc036805b071a021c3538cdd09d200ec58a85971181021e0bc8de30351016e1c6806d02f2018402d406d801207fc1c681790092018403681c11f46091405781ea80db06a408c8cdc80b73b84460400980b60024713868d1d5d002602481790352035c004805b00da023c04680871bb2387c0ae8d96810f01240598fb7048a04843ca406d863a035c122879502f22cf4274806d010e016c024803b00c2337406c8e2101de003c5b140d999ba2cf42748c351629035e024803b02f2018406b810f03862ee405e80cb200206a42678b1a81af05e47d1838d009206a4057c4cf0ca1021e0bc8049010e035c0e080cb03520bec05740d785f605e4024810f0386032c0d480af864e0ec2043c2fb009201840bc8c41012600ec1228795201a2d2432183270d4d01b682581e500b612940908e2880b700241c68361015e016c13b806d189e137404381bb0ca6418c06b815f1b9a083c80840d789ba2bca043ce0d07ca044a036c361071a02bc02d8277021a00240bc804901ae30fc26e810f010e07940d48137063a0c9c7e18553076201b42528e1880db03640364087810e3e6a036c1bb1e3201b2043c361071a02bc02d80d7187e043c2e384dd04ee0434004804900c21a9c18e84d1064e088c7db81371f86089c06c81bb0ca6418c036808707f617941d7406d95e639fc75d8ec707c601b2111c0cf00ee08742fd8f43056607a66e4815f1c09043e2e38009071a01246f1869509ea07a430185450b3612dc21b834081af0d841c680af00b609dc08680090092018405b80cb048608dc7db9001044e021c25280d91da23b347448ebd07d601b202dc05b02f208f40e08f751f46091426e84a51d9a3a2475e8ed907ca02242c38232815f00241c681791c2a3b2c06c80af047a07047438223048a022461083f31da902be1b0838d1d96002470a8f5f0ca6418c3ec8ecf1a3204340248061010e14846ea408782f23104133803b035204dc26783270526168421183c680131b440048087015e04c475740af9a3203a4133817900923edc05b8585187d021e00480e505361b441c6836102f201240438e3d02b6373406787df064e06a2043c0d704ee043c329906301ca05e41f28347189e021c5c2400980c205e4616829b0da209dc1c6836100921b7c36080bd187e13740048ecb1d9e0fac0894009815e020c04786cd05361b4413b838d00123a9a057c0bd187e1374046808f05361b4413b838d06c202bc37d8113869a1adc78b81128df737340ad8e3c80130f940048fd101ba38fa36fc04902f2018405986c08b0b22bc0d4429b8da2161414d8e251f86388a14dc0490076018414b815701c60a5414d8ce7016618e22c2c6d1009200ec03082d50b0a055c0718295053602cc05c90010c7116163688049007605e40308c351c46161439a86cd187e0a4c14484b101662bbc31c4585816e055c2c246d1871a05e40308fa317863b840a946c199ba06a234ac6950d4d089e7048e191c2a38346fd822700111a9e02481ea8d2b378c1c68ce48d1b04bc1488f988cef03a47c943d387a6))) (q (q (ReplayFast.packedGroup 6 0x36844e0820293d330fc6278b3d189a02dc2cb898a92572eb4110821f19f2094c1d247878e721d0e0688d0a853f3f6414f80b701490a7e0ff8fd9189e2cf462680c70e86087208ccbb1023207fc07a890f02ce01dc3988009053e16143c3821c80cb27a42f381ff0ef216b42e4812107921e8c43a806512a20b8c03b813487930cbc29d81ff092e166c3688e4d125617e41e4866c93d3179c0ff853b0b5a122420c859b13d106ee19781ff0ef214ec3f181a30376254463382470ac11f8e09085c9063a0cbc29d81ff092e166c3688d5b07623934495838d0bf219b43f18b4e93d3163c25987a310ea2ecc487492b818e19e45a247219682142449541f78e4210a208ec11d010e01bc29d8ce50b8e259c4f481ff0ef2172c159811503ed047603780871e3604724f4c38d0012349a4efc45b12991cfe564873f13ad276e1eb86a115061a124d3c0a31f3e342a327c9a71136163c2ca859b064e205c2d68399071e14843278fe8934f226c2c785950b360c9c40b854f03fe1de42d68399071e002414f8fe90c9e084c2b083ff048d260e2e48e0680df01bc2e580870a76260c6e889a70566104c5d88b972015269e03789a70fcd2726071810300a620e24d3c0870a76260c6e8806f03fe212c19b868d05f9260e03788e191c2260a492c99900492386289850711c2383c492498b9bf208724c1cd3711f9256e34687749263172420981be909737440ff84890b3612d406c40978b3a025a41cc1ff08ce125c19b86d08fcf1f9c284851311391f9e425850710a91d9619888390fe1025e2c780968cef0c8471b451d856613c60828e01100a142442442a18d423f341eb40978546025c15043af83fe37441988bfd09120d4625a8bf8868f12cc28e42fd977e06ec58941bd846e3f6204bc1bb177101be2e580870cc2259c02b84b10b8e14ec2d681ff09ea025c17e84f11ba2104c0798695075e1bc42f690011eda159c03d8fa500de15740b68afb037a3c0a17ec5c7010e12c427a866112ce015c29d85ad03fe048417e8dd108263fec34a868d0cda05b43b242fd8242172c04380970cc2259c02b853b06760bf41ad88c0812f171c25884f50cc2259c02b81ff06620c843468097080a07dc2f3900106a23db461d41f78962171c2d681ff115e2c5403287e714b9025e0ff866112ce015c190868d0b5a12c434a83310b8e13d429d81210eca24c44578b1501de19dc4e0819f068e155409a807d202202d47b681f7012d24c629d85e70bda17c46068931101e0f6c10986788ecb04842e38b830eca0a9a278c5c70b5a0cec17e8bb70f7e0d6c278844c814f336c0538398929f14c41cf8ffc927f00241ca49399e7a2c523e7c6570f9e1bd248bc263122d24160ff8904922f2c744a849138a62208a482c53f0b0a159a043c0871207241448147ef88b61fbc7c449118a02143c22d892492072b542848902920b140428789048fdf1424491479d8f3a1fba480ce0f1315221e209845690d71d2c1fc87ec8fdf24e42848b5a8f3b1404287893e884328842108a210f3a24423f6c41509161f8a27ac55306ba13d22acc52f119513ae20d849b15f506fe2d785a10be210da043c1bf101a172c043440f80de0a02023c32d008e0e621abce490065011e0238438810f1ef420982b31972021c2aa87ec810f104c65c83591182021c20741bf901a04740df429f853e04bc15342958fde2c9a08ec5c703fe0d640908e1b02a6356c20f841b102228e480b81bd01ae01d408e86ab072906fe40685c7037e154c1ab87d909d613d20dfc86b101a0d640df859f052a23020dfc80d06b221ac2ac85c7120213d40df85c70b960acc1508f97083623020dfc1bf03fe049c22080cd110e034c4c7490190d613ac406486b8b8e20342e58359147234f452e835903fe0494078874089d713ac274839701e23cbc2b045978c0a33aa171c2e105c603322acc80d06b2171c43585590b3e0a5422b455990d606f4406855909d2165a467c021043d221e806861d10df17f42fa85668b2f0d640ff8cb90b12165c07880ee8ab320341ac855890d720341ac87071471209e485850f15b5207e46a850f139d190e72486429037123c21d8437086a0c7c5fc443b891e105c27d8bf9066610ea40cc691026919ae10c866b043920462cd843f09e9066e0cd89d29017166c27584568fdb16bc20984f105661fb2278c4f109d2230409382951746405a3f6c4130fda05b47cb82eb0916195c5d58e49100f04940814087837a1efc20981ff024a021c019440f89fa103c7c74087810e39223ffc7ad0bb11fb62e3829f053a111c69e455f8c0617e42af47e78b36110c51c47d98aa60d5c27e47d7863600ca3e8c12501151f3e18d8bf88f9b06f451c47c7865a1c9a3e2c5dd0bbe2d7a3dec359201d1ed620e872a8c2719543aa460f85ae38c424a8143101504365578575144a2ac45308261155221ac2d183e5180e14040868aaa850b1254309428381fa3c92086c5bb0bb2184c34c873b09260a0c1428611035e04342a3860e8aeb28942ba8a608f670874787866a8f630f944ef82c312f11eae18687a781ee2f2a3cec50916010efe209872a87770efc3ce83bd077637023cece9f078637121dfcdc71d560efc75043d19e1e0f42105cc9f041507ae20d881880c301840f5410f80c2043a2e1c0610b85022e030808a815f) (ReplayFast.packedGroup 6 0x29c514419b94ca1af45624191916e064456b40db81b6209a0c7c53316bd036e03288e70a1e0c02053c45b13c1022658f86490b4636b44ef85ea80b700547c2805a80c3171466a405b80b6066c3d680610112143c00a86f3120102262ac88c680c3005429985370de62fb202dc05b00c2143c4b7406180ca01842db8015118e22f44658cbd04b2177c2038da9118a210451585f104910186032895d0a1e22fa02dc5cb00ca0ab40d280150b46018405380db00b6207c26681930c9231942f5405b80ca172c1568061002a029c06d808911be24d412c85df1b52248c02d8852811301942e582ad00c2005404480a701b606940c789d30bbe116c46d8287075d063e161819918c9036e0d28065031e143c4a380db148d063e46888ef11d6066406dc0991b5d02260d287090c9202242db88230bbe31944e98199093d02260c7801480c300542d180db0b1a3cfc0fb86f300c2022428784cd139d022640f82c304b21cf407e892280c30184115808883ef01944f088230b6e07dc47b43af8586210a1cec0f10486281c357834080b7096403285a30b1a3cfc13880f700b60922143c06511b20264209824902a617c434e8bc4849316bc0ff841306b22c8c0a9824302361caa115c5df00ca08ac28789470c9626ca115c8d10cbe23ba0c7c1a500ca029c0c781f780ca143c4a3889f1365063e46888ef11d6066404c8db281b717742ef85290f8902260328a01149501860328a550a1e23ca021c5390a62268200ac0610456141c1ce8061002a14fc40680430c9e036c29880890fcd036e03089150a122c1a044c1f71ba219741f285a303fe163479f884b163e0cdc0c68033097e3542021c53f075e1f9a00ac5070492142448a85070a26147412c8577073a140429d8dd1049216d41f2842500c2168c2ec858d0e7a0f6434c8f3f01ee036c2038287163e195c21b8439031a010c1da85f9061a336c4af8839096a36f40448763002a12fc42f401587ca168c2ed863f031e00541e586648ec712fc44c451d8a0e092428489e88a271f54280c2490a02141c55442498a0e0f941ce806100ca168c51f8b0712f2147412c82490a76144c575873d01ee195c44e8aff10960e7c309c30d0ec5144e03280610a0e1f541244507873a184c03084210eca117c283851300ca24ec478891d0bbe16dc48947658a7e1d92309c0610c2616dc3d841bb8b4617440dd87188fab1dac1ce47b18a0e144c49d88c90bbe2e9a309c5070a26019447844bf82360d1a1cec06111c1092651f87b1160100561cf839d002907de03288e90a1228fa030c4bf101a07dc0ff85431ba201842588d350c25018625f880d0b96019415682490aea0b9c66181f7096234d432e81ff0a8637440198d51091217143aa806101da04dc44446138bce184a25fc24903ee20344998967031a198419b853b1ba207fc3ea8577097d1f560328a248d8f1fb432b45778aee25d4298897a8aef14cc29c8aec897f12c41f285a30e5217ac7fa8649163e274c4a589e50d7a1714209822313790926124853f03ee07fc40684b10cba374469a84bf170e27b2286c2d10a7e1b0410e825105d912fe124880d0b960194156865d03ee12c469a81ff0a7e374401984fb0a2612fa27ac2130ac112fe1738dd112ce198425885af03fe171427a900100c21684076813710910efe2d783be86eb2d546b183751d49092612481f700ca198419b853b1ba212c44b381ff0b8a104c27a82230d8e0b9c00789e70ea9092628680650f8a09242db84bf0f5a332225fc1f7091e117c032850d049207dc4e785b7075220a2124c7c512ba29541248a56885310a425f41f7901a259c0c681f70faa15da0fbc45b101a259c0c68661061a0194472851311f216cc5bf81f70e3215fc347826f138d23960328a1511ee36b44724a158b662dfc0fb87190afe1a3c13788d48aef01942bb8513154915de46d8dad11d910a62bb842893db179c4b3866100ae12c42d685c513d9283e20d872a93db1abc3664281850240024c5c98b043127a603288e88fc7313c3f1493f927e349a461cd1f118614c44b849db8a76226c19384b313b5272620f8982938302bc24049438bba177c5b2406f806201ba374c5430dd124ae26780ee921f049431c490d8bbe250a037c02f003e3dac2a1806e8fc7070c11b82188f0f216c28488b88c9f24342848aea8a3b2c1c2998978846b260c08141bb8bbe17647bc853311850476393848b03761142043c1f5046a329a037c1ff0c721b442444065823a01bc043853b0b96019428e8f470b3616542c7864f13922f3a327c1ff0ef216b4601451d823a019417ec2030b96147214fc53b03fe119c6c1863884071e2c284811988b6213a032c06f010e14ec032808b8656212a032c11d00de021c29d85c90242019457c808b196d019608e808700de193c0ff87790a7616b42e4812104060464197831d099e1a5403284690cba27a420f872312a206ee0b6866c80cb01940dd4119810e01bc327811d040614ec0ff877905fa04842e485ad0912166c2ca84b3096a3c141d8878708d2005c0d0829f02322544072824702da01e42c2855e8f0f172443a8fe9121d080e09081ff0ef214ec23384971b063c1472687870bf624ac29d846700ca1f8a045c0c9019607fc3bc853b0b5a1724090835515f230fc0788e1b0116107c20d89510802)) (q (ReplayFast.packedGroup 6 0x116c43e405d88b626c202dc48b2055010e2ee890c8047292c70789b2802b0d6432e84b1132a0182000c04300b614fc00a80010656022c00b802303ca0e62011c5670bf240aa000c0011205005e19584188017059435440018086172c03282ad00b614fc00a8f1109ba0d8403980db05ce3a54661800b0002154c2aa80170ab6084481f820920960af48038dbf1cf639940db808500ba08a474983e32041005e29f81fd0dae3a2c0bb81751cca05c411281f680033a541b0856104563a6c128903f0412412c1f48dbf1cf63994042822d00ba00041a78d5d07720f0c1de838d07ee3ae2005c043002e002c2aa855300ca010c03982e700b614fc00a8f1101b6172c1568e53198613742d7806b04a6156c15e9007036e3a4c01180a5043e2f54456875480473a541b0801d006a0cb403a84db175a3a3c290876100463572035c1fd1d1605dc0ba81d91cca05c40e4400b80ca010c03982e700b614fc00a8f1101b6172c1568e530ac22e7408786f300ca010c03982e70b960ab402d853f002a3c4406d8e951d360fa42b0825309ba01ac00580a51cca36fc11881cf02e6021416c410f84a23a6c729853f1e22007410184db175a3a4c27e80a107ed01d61968075073101ce02d80150de6010c032810f04a60b4400a81ff00d601ca087c04300b614fc00a8f1103061bcc7d5853f0ace17e4168806503fe1f1c0878821006207c46fc8a790d81060e021853f05a2159c2fc805b002a08640f8806503fe1f1c27d8183050d080e00e832d03f6136c7478e7b1cca130428f81cf126907de0e986ce83930894367410f89f6060c08180330636043a0c1c437150a2fe2039c0730b0905de11e81c102f20862005c56103fe010c2c2825109ba07f4032823d0382060c018817103720ec406d82e71d2a3a4c74d8e7b07d2002a0bac9fd0cd501ce1ac81f70791016e021853f002a01940ff805b016e02d405c8253120a1b5c2b085f905da01cc5cf809f044208741ef83db02f627f418c86fb181101ce02d80b9016e010c00a80b5120a094c2b085570bda21bc032807300ca17141ac839c80e719740e0806080b7016c0218015039207fc039817505fa0c04234889b06aa19ba0bac0650392032c03980430a7e005402d80c905da05d47d88817064e226c2ce81770226080c81f84d709461e1a101c6850ace17e45b941778c6e083c34283d682eb240c039c0650392032c00a87d9038212e40ba405b80ca0724021801503fe01ac24f84690cba11b42e58065055a006c06581c701920bb41f081fd002a080c02d83af002e0d5420f811b08a611544e2859307f210047098073106e18bc14f8e651cf63a6c02e823102ee147c43c446d80ca010c00a81c9099a07fc24f846900360294017865d019601ac0e380c905da11b426b8fb706aa0e4c18684f1175a128c0c6873e89e33edc2e58065055a07fc28686fb0c6e1d84427884512a62142236c06500860b4454f846d1235135e0328043002a172c15681ff08d200bc00d80cb01920bb426b818d04121b0439f84a38b960194156829f0e6e128c74a44d783fe11a4017801b0cba2eb437d8653165a1ab409b44cd802a010c0ff849f08d2006c052802f0cba01940e480cb0a7e032417686d70ac2087420083ff1b262cb422a449f808600540e48065120601ae065853f0aa61f642b08b9d038201ac1b5414b8296127c242859f19f1127e0a5848688db1acc29889070a122b721ecc585041206e20a3c2d1005e006c360865303de051c06642c393ae383c564429f80ca28bc28488e68393010c00a81c9058601942e582af0a7e005c0ff846900360a7c10184f08587005402181ff039211a408d801700ca14fc00d829f0b960b0c13583d9106e03944e243d984d6046c063814719f2155c78285610ce6257a161c065002a010c29f8017039207fc234801b053e172c15682e710ee0194517850911ce242a14fc65d00c2153c11e84db1801072602180150392240c032801706b20a7c16183c98792090e2c582428793171467c81b903e213dc22b816902c60b22161c0650b960abc08280db05ce37f4424850f115507260218017002a01942e582ad12060d6414f81c9023e107c27b8455003a042477a429f8a7e07fc2c280cd0aaa0a7a0fbc3590392167c0fb429f8ca213f425c823d0cd507de08f8cf908a9066e31c8e3680b701942e581f70a1211b2021c043002a016c7a3832b179e12d4334841880b7016c48140a788b6294a044c45b1681010e02180a700b60054101830107b2066c0c683af0bba172c032829f0a1211b404484d6853f0ebc2ee818d00ca0b0a0cdc41912be0a7c2cd858f02362be41e4404380b60054021879d07b2066a021c06500b61e64021805b002a0f6448142c383ee02241614407829a1a2a161c45b13ed07de22d8a4c837705344ff419b8c4601943cc891b03762ccc4a1404393c2010c28481bb123e14e446540a7953e019402d80150b4607dc18083af07b2277c2f5864d014e116c0cd41f780b600540fb83d90586230c4f043d993b60f2c40b41f7953e019402d879903ed0f2e02789a6875f116c39043019222172c3f74043808606ec59442c380ca1e642e88719153e168c31185d8850f17141ac841310e62ef2124c45b14a108ae2b0904b09f907de0c88822839317141ac81c88337066c4b540a7946a) (q (ReplayFast.packedGroup 6 0x76e2a381da8c4f00a401584ba8c47182c09a4621964a2d341cf8b5c8c2306e40a845d195762b8c1cf8ad086073c3c1814075809e01d20cdc6d1033516de059807a8b23169435c446f873e11ba292c0330a4a038c2284571812602cc1e24559952a368424145558ade1312294c5350bd5149e3fb87e08a3b17742f08b5683eb031c0fa851c8a3f0b1c176851d858e0594791451b8276112c1c8451396862cfc2a48b46861716442c7830a8a1f17744d1450d9a06086227bc8010c421dba26dc78103c21f0a1d9c4830766180c7e6863289af0b3474b44c58b4a38aa25bc495111d12be0a888368947058c35d82c8887709f4229443788860a8a213c093011a0eec3f5440b8d7e0dc21bac5f10bca17bc007900106e90f361e6845088070d6c1214389846e343a1c1c32512810df617c8f1c86f311946ba437786ee0de41c4837d070635a21bfc7150f6a00ca1bbc37908060dfc1bb8d78880735b41c28ec2879b032410d4387805e0cfa1c0c4350c0610f21bdc45f10b10de61c3838106f20dec6bd43819aee0e0476943c98526043219ec05706790e1e7628ebf070e35aa1c5c055067d0dd61ef81b686d3082436d436386ea0d8a149cb7705260da46b143639ace3abc1b78ea6864b24841cf892e852737841b18d5e8507032c7f942499d5239bc2708eb681f32ee415140c58da2256a035c415064a0bec243406984c60af4346405d982e1d0437840238b6a16cc0444015802a01a45184015802a01a4286845b1451005600a876b002a01a4000802308be0a0c29786f31479008e03485df00021e442978a2c802b01a400a80c500ba14c40348001180e092200ac00100d2008c2ef801507920a4c3c84015800201ac0348023018a005407c845f179e28da07cc6570bbe14c44128571179e2f2c18685df0b4614c42ed863f08be03e451d40158bbe03dc07f80150a621ea422f8469146d005641282dd0b6a26d422f8015135d0a4e2ef8a27135a117c29882dd144a03dc5e740c5800201a42ef87910a62289a02ec45b1489008e03480c50bbe000414987910046017415d862705ba109c476429380d203140008283980e177c4dc84db08262d8416e40c58a5e14c45234069818a01a41c589d30b6e00042e7871b04b23c9407b87190cb21a3c58f818d0b4625c47078ac51e962ae468f829301322b3c245829b178e0c341e68aac8463173c38c871b0dda08c2034c06b018a01a44e9838b087609642db800105050e2e06289d304b201a42db80010b9e3c9438c868f071603f4251438b8b6e00044e982591e4a03dc77c428385062b12034c0c50b96102c55c85b700d600044e985cf04b2383c792871f158a03dc3168bcf17962ab4186845f08060e2c15680690279102e0628ab915ae031429a85b713a609640008f25104a03dc07e87110cae2b120ebc0250836075a161c091011a087a062c5cb086e135c3b585df0b6e000406282c30b9e209438c87170d1e1b4c36e8ee3096e102c257854f0cc23d5c588830d1945102e28c8f57081512de55f84c5200912be38f8635096e274425788d4818b10dc26b80010b6e1dac2ef85cf104a1c6438b868f0d363b8c16180c509ee184464b86d915f913de28d84c51cc21a4a062c48d18c2106c27b80c51dcd13de2a384c50a923d5c4e885c50cc212c43df8335044513164e58ac90a4e1b0a062c493018a120221bc4370002177c2db85cf104a1c64297868f09ed10de00084d7091e104c21b80f70989141e29f8ca489fb0b9c00744d78bbe000428684d709fa277c41644fd88be16dc00085cf0e32168c3ff882d09fa15dc508818d002d135e28685b70002141c28685b700d6000426b85df08be20942988ab50f962a8c23480ff179d135e2ef85b70002135a283c45b0a0d14362e582ad07d1141e2ef8ab30a622092280c53112c513f6000877d105910861688d1b08422fe221dc3dd18b210ec3f844f7939e3d5c56044f185a21082262c5b70b9e1c6434785df0b463ccc26243bd8bbe0ef226bc52f1049108613481f11e4606e43564325882a2e343a5406b91261084192806b064a000426b876b10f614c4603888089af0c94000887f09ae16cc44044d78a5e135a26dcc070576295a26bc5df10491336299853110c1131664e89ce864b16dc21080010b9e1c64347832510da3d5c44643258b6e173c38c868f10da32741ce845f01ee2224192888a898307c40e444a3966e249c24fc197163d11b6258875488633c3401244218b960ac41f4c0011d650f8e29f80b704a62f7410c43e188561d5c0ca8948879314cc2988958878718bc16743bd8a6617621d7ca7f12c9051e0138146868f12c41a3439d8b523de21a7c58f10150d062e28810848b108412242138ada084a101c02904050bf614f864685b31d343e742bd891a2f3214fc4b30ced08ce1608232850f105c50941458be617bc1108145043d08f62ef8c5684631694262422d8bce1b32115c23716a1076e2ef81da842717a43e44203803a1dca0fecde50dbd07de3b88b2c83b3178c66c41cfa02a1bea0e4c7710d81060e449852f112105de050805507bd042e3f683b10192042c435417580aa0d020b9c5a10d5e10c472a41718bca31845074159801e3cb43cb8456821f056440a40db80c2264c4bf408b8bee17ec10c408582da2f5a03ac213181d01ce22d88da80d7) (ReplayFast.packedGroup 6 0x3c2078fc302290dd62008246844f169c113436783de087216fc01508210b5e205837681eb166c2ce80f485a700747eb415b82b6372215ccff105723fb43cd8954857324dc7f6899c831f063c4cf42799ea23c82001c01f0bce0ae413c84fd003e00bc018839b0d4e000c16f8367049d09e600f82b90bce0ba42ba82788573179c27c807d01723ddc1ba425d8056100c1bf42418bd6097441242118da61a3c2618ff6839f0b5c15c416f800219ea0aec0190b6d01d629d8c47076a14ec62380750c7a1582094c1a1033e00ca03ac15d025201d423b847f0df2179429d8c470b5a05bc0d081cf0422384c39687fd09da0fdc5ef82ad002a04dc2088e03117505be094807502de19e43d1814e82df01d437c802482bb04a429d8c47076205740cf8a8282bb01d423b847f0c8504a629d8c470736257c2338967004612d468683b10c3e2e7405c8129066e07f439c8d570b7e05742d489d482bb266c2eb863b15c62b9c65a8ade825314ec4af8d0d188e0ec40648b9d096a119c03a86f902523cdc012814e825302e4233832f03fa1ce46ab8a8280eb14ec0948497025201d42fd860702ba2dba094c53b188e166c4cc862f076501d6120855b0a760fec80387f302ba024c03a86e90b0a048c0b740758482156c29d8c47200e08ec03a8e3700ae194c12a867901a61e8c02b80930b5a1aac16981290d2a207409e41298d2a04a2169c6ab012604d434a869718a9090629d8c471c6e024c2ae83b10bf2032c05c83f900d6120c3f984230dd209520aec47d02ba11c423185e50a7615741a1821104820b4a167c655059d0b4e108853b05a61d64167439387ee0e4a2fbc5f70f810f861f08757139e064c4b746fb80ae01446ab44918aa613fa192c941127a0c9424846f180ca1552370c0010dbf16cc41246259a2a1572189c3130c49192e2098323066e088a105c20b1a5d11160cc86fc888316a44c2443f888211247874387888a10fc787436f9df21ce2040c53f010107d600d8386810314843258080836b07d40a8868a80bf34b40da836f1b15016602c805f1ac1136e26d883c8d8f3efc7d2821c863b0cbc18e86c70c711b6e0508a02836b06d462e8de68db3313c5dc82c681df1a3401980ef01620fb2367c5ad0b36165425984b68d9b197401981a105f912de2e4868d096e00ca363c1250d520fbc0e146c18a8612d40cf843c89f7166c69a84fa8d7f3c3c34d46bda01e0d4c5fc46a98b921aa2031c1051c323b34739806319d220121f6c26707d91ae600b8bcf0f4641121a8c53b1e8e2f3c6e883508a9b1524299850e8a4710542f285af0a461532359c489092e015c07746b186420cd434646af817e02f405d8093011e0edc2f685f90bf601e480f88b0849b104c12683a08d271a4c420819710b91aa61338df6850f1bdc143469d824e0112262c5dd09891a6e622850c8d33123c1ea4693833227ba1f0c4bd07c11a16048808d04391a0606380c90aad19de78780328ce7116c459456f8f1a140601886e084f7050c40a410f821e09ea188c3110a0111ae011846b156a008c235800115ae14c46038ada885f10bc6ab446b8cee0054235867308d615bc00a8065180e27ca235c56f08d519de00a856f0cee27cc03286811bea0b7407e89188d0314bc59746778ade00540328fa10e321b4c3478c070a5e274c58b84c381fa09d42618fe48ce7019411887ab05b915be00a856f0a6a01946fa8c0713ad15be2b7801500ca14d4118830d11aa1e9c16e456f802a14d40328231062623fa118c5a3046215bc2b68c828cdf2fd44f54669980e018c16e46658e621ce41c842dd85ba15b42bc8f248a4f12f4293406b891601aa20bc02f13910d3620b834c8cbf1794796800f0bce08e46d046598bbe253a08ec413023912fe25884be8aab084c2aa8824890b023c0498484884f0a4c213402392ce008a328c6a7138118ce2e48125083e19b225bc125106910be02686328047008c00b80150ca2225c00a8023002e19444af84b50a76000421780210cb21f8c2e582b30dea1ac416a84b71e1519660108595002e14ec19b850d01221962217c001085d036620980d8885f3e8438c85a3180e347c4b88f7912d110a61868418814f2a1c2988a7c8047008c6c180a70a8600542e5842f056610142148419203a243c04b442f9b0600842e48543024219a4327895f08320cbc2cd859d1e0a143457c816d012218d460944298042150c2d68bad011a1cc408a842f0e0a10a4332442f80421f8c2e4865f0d6205a46098fa50431029e000842f0002029a334c0210a861f8c4a889170b3a0f8c5d687390e0919962d6870500a203ba214c3e30e71029e359853113a61394562402388320c3400084290046277c0538824885f1e4c340892d09ca294a214c5d30e321b4c214894d085e1df2214cc1b08522b2232fc59b0b2a20ca32cc4130646260c17dc33706460312085c6c70cae1bd417d810a8ca3104c7fd900f02422e5c1a383230701193e1a3895e8c9b104c2e481210cd908d62098bbd1c921bdc11a4097812e125a2e6c121068d139607e8c8f1b4a1732103cfa1040e1392325c0d30441191e368895e8c7f171411646378b921684229828f001d18d63fc85850ac118ce28687df016e07ea280c45d1ee50ebe1d78a7f0a0106160c286d1017a070a317c5f9061118b6540839f1521))))) (q (q (q (ReplayFast.packedGroup 6 0xfec0be83870ff208ea008c29900210356246808b0e5d0336045848d18c2036c168814b013e07bc39780cc812f0b443a2859f153602ba045c1d705a214f424685e508fa0eac06a80970116182204bc2d10b16001c67c83651e46161c04f809681170eac0eb80930116048e24d858481bb0fec11d8ade811703541d681d708fa024c24682d10a7a022c79a80330e021b6a045c2d10442022c05081f1006503560eb8005075a0eac23e80930bca123416889f90a7a00b400d826b03fa33e479185870b0a027c1108a0301ba17d423a86950b9204941f680d5099e0c0c64980091755037624685e506863eaa06dc53d1ea1025e168853d043a088450181f10e01020e0c686f080f319644e9407183620fea037c59b099e0fd202cc27d0899013e43388710326214a01bc2591b5226341f38928806b14cc0f08261039d004e02c8061001a002c6d385ad06c209dc354811507f601e401b801300ca01bc56f84e1012e036c0418db91a62370c0a0804f1f7200cc314803500e1036e009805907f6369c030806515be138403c800b022a00342d681d51ac2013c18e8398812f0164354800d00f2004c03781290b9205ec0fc8f310f1d020e02c800b002601941fd8277097a0d840418d55028219c430d85168107004c03284bd06c2408a027c5c902fa10dc7874013806e01641fd827700160d846b380830026372406d8e7c806f002c08a8059001a01e435485c90b5a013c36886e91ed6068c3468f0f0546110c1cb40138106002c6b3805900c2003403c83fb04ee12f41b0817b20be0c746e48ea3006e2eec1b482f50c5218ac7468ead1f72185c11281b300260c5c1dc83928107020c090805900161d7c00680790d5211a435c8c291f3e07a2041c05900f217243bc82a280f301641fd8277011e0244041809303fe39f47568e3b0452025c03c8e231d6e037418a40db8d8a2eea04bc121012207fc04980791f221d3a03cc0bf017a0164030855680b30034005836102f201e426e835901b609dc02c8097011e024404981ff1cfa3ab47538e3b05ee0fac35b8fe31e2e152c71182970aa23a6204bc5ad00f212c4006817901b6002c08a8b150c72198203cc00d1f4630fc05e8179063a38dc0068fa3187e02f40bc8f71189a16746db86cf024a013c02980c7167a165c36c814f06710036005841912be259c29d832f001a048c03c8761012e04940c24079801a257c25a8967001601e403681d080f301e40068da7102e008c4b38adf12be16542cd800b0b5a06f40a380bd017e20f42ab85490399051e4b3895f0b3616542d681bd0246369c40b802315be01e42dc800b083214ec197800d096a163c2ce80170da2049415381471c9a091c2fd81cd0a2615242d3814902da1f6a0a4c23905aa0bac2c285bf0d1605341428b52828f257c2cd81230b1e049457c4123801600344af84b512ce071459a876080f3106440b80231b4e005c5a3830d16622d9c2988a1901fa089a006c8170046369c4a28da7102e008c005841912ce14ec197800d119a257c3b486d1004224844a085310ed20e5c1aa8e4d0bf201e42b08585024605247828493064901e62ad80e10431003640b80231b4e005c49485a708320cbc4af87690da225044b38adf095225142a485b9124214c432c8c4b0a1e08f449782d50926078403a8fcf029a23ea005c00b102e008c6d385ad0832257c4b3838d065e166c2ca858f1ab600343688e0b02361f741578fb701a6072c42c400d801610644af838d1ab614ec40b80231b4e0244013808d03fe233c0068781025e34aa005c00900c201e40058049817a02fc2ab400b80f200240308b4b028e01243688e37071a066c0be80310dd201e400480611b4e16b47db86ff0dae002c34a82a51c35002e0bd817d055a0c2479a800b058d0c2617381e5802a0e3a03cc147001201840248da700f21b44374819b1c6e00c40be817b071a15845ce80d303ca1c3c4a881c9002a0ab41c740798a7601240478093016602ec05f90291f6e32240108423071a38dc2ae859b0b2a16742c785f91a360c2403c866d1762103a211c53b0aba02fc05e80bb0126023c2f685f900f2115470d82e50a2a1dc21c7cadf059a0e3a1d8cadf100a1e2c7004249804e00b43e8423b89c609220a3c00900c201240a38fb703ca342a0a3c147071a0c9c20f800900c2369c08d8077201608ec22a438f95c23a6211dc4d1002a2b7c156800907f6138c12484010aae0384726823b0bf6262c3d14147883e00bc013802d001201846d3838f0d520ec406c811b00ee005456f8e370b1e3c1457c813710ea002435483fb0846137c23184a51d6219fc0a382cd1d29118e75a867f028e135a211ceb3094a3aba1d8c009071e1aa401780610092369c2908fb701721e8c2a186a10762148400a841195be0fec1dd8921036229221c7c41f005e009c016800900c201246d3838f06aa10442e481250d1a1c8c153816d06ea0acc03b80cd04721582208cda70822046c15744119b4e0ac464989c4858b0b1413a400d88ce125c197800d01661b42207c3530b5a110c172811b00663c3c59c40f58176059c07a80328817203c1d1895e81d3041408180e90869100e63d856e87f739ac2528e68876702ec34e403f8b2a3a042a1829f1aa21224193803f1f3e203a01fc5f3076601f438580b7007e08721d9c5e516d6) (ReplayFast.packedGroup 6 0xacc2e5810500022c841d881af040d03a62478bfd066205dc074419f8bce07ac298852f03ce1a3c00084cd08d622943a4818d033e21b47d08e0f142209bc38b88a110f6095c77184fb115e229c2a4825f200a124c2d888a283f321b40c68ab683d700042ef86de83d321b4000856b17f9079e2d980011f5907862d183bc821710547b0810a83bb0ef4432417f8bca3f04774411982fe008a072c6ed032e15f2041cda710b203944298119109a14d400a808308d504660ee81190bf20ea407288531b4e216400a886d00ca078416e41dd9b4e077208ccda710b20394429886d002a019405488410a8a079c42385e705a216f4427811909c9079e6d3885901ca214c00a806510da178c12d81e704621cf418680f71e760db20f3c0e510a60786297885681cb369c42c81dd03c20dec3b588fd004600045e7902b00b60634029860710a2216c24a885910da040c37b8ab71e16039442382d50ca5078642d88590b6607745bf87171dc621b40f08023000228347a5885501ee215c7bd81e7092a211c002885083c321645bf871910da063434781dd04ea03dc5fe884d073a215a0eec859109e383c43641d59fbe07520a5c14b1249075e00d824883ab14dc22241d185521aba0e7c0e71f25073625c87cc8397107421d41bd890a19420ddc93f131106ce2f384b10b5a150c32e81390c7e0dfc131825c800717940018d9c834f168c120403f8bda00fa0d1ce0f14e906261048566830f0b44128836682e3015420c415b853e1b320a6c051175903e615980f88297001421841479826262a09ccc6b092d036e1668c5481a3274c2a48a18819b18b454e40a3896610f203cc9f1143201e450240978b521962045c5390b1900de0ad8e3a800b022c04b85fb0146001400e82630d16033424680370a7a0f5204ec5c9190900160458037091a14f4051809d078a123404b80370146007c00e8615002a266c04585fb01a22f040128005143a1a2c12b859d01b60bc42c68f3f057209bc4ea409d813a280a06dc53d0cc2062421e40a3806e025c05186b481a3123401b829b01a2013450140d1806e14f40518698806f123404b8c61006e0ccc18f808b0bf610540a686550bea028c0b8814a810f16e42a64037812e0c3404586150bf600dc1a28139010e007400f832900a2036c0128a1d0d16098c1218015048a051a043c08701a2166c25c80a30297022c246853d078a12045a581a281a304e40438031067e00dc1a2808b0a7a123406887cd01463d443a183c481a3028c134808b012e17ec29e848d1ea20f1406880b70172158428f87f90302265a043c08b012e17ec0a68139006e0d142468c610c2a00cc35381a706320bfc04382630486052a043c48d012e17ec04585f50a7a0f1404380b71746147a0a6c02d037504e60458097091a31842fd832706420cd432a81390406101c17e4139812e0cd4190808b0bf6133c82e81c90146022c29e848d02720f12051c0970bf617d404580a28273025c2468c610bea1a5453c4037812e022c24685fb0bea14f401b901100960f6c051c025091a31840c340378116025c30a81d7006e007c19a805700aa0ca402880a302722e5c12283e11cb104e620d808b012e17ec2fa853d0b8a27d423e8f508147098c15680a30486005422382b902720b7c6f640a3972e091475340378a7a022c04b86150836123463085f50bca028c2ce826304d219543ac82ad04ba07143b080368147123404b8c610a7a022c2fd81d7083617d40c38745029a05c433e87f90346028c1ed41a38a7a2fac13c41878836126c1d68a1d0caa2dec4fa4097891a07ac2468097011614f40d28187101e3e7c1ed41878bca025c045853d075600140c34189802a3e8c01b82ad15be01c406a4187834a1d6472681858b5a35c20a7c17b1b79035600a8a32806f005447a8941119a238c2ef8533006d027e11d83fa812f004433e89670a7a3932008c5e50a7a027c04b83ad004a287400280d5029e0614131856905c2004430e855c830b035401280050a7a26043b6838909de15720afc94711a222fc0cc88ee829f053c04583e0829f14f42f2809f012e00941d68a1d01aa00141d5808b029e057c131856905c6159c2ae8e4d01a6139c2e38185051e114a0c2cb130ec221220afc185091a027c04b8025075a2874045814f1406409c33f82cf00aa057a0c2c08b0a7a025c0c28025029e061c0688502830f14f404f8097091a179401283ad143a035436b8608830b025c24d8024829f14f42468570809f1a4c027414b855a091400a82b91cad05260688d58828f2b8c15d8ad882830d341ab40d58c02162c79140cd88fa009204fc08b012e14f41d680251b7a062426a83ab0ace39344cb8189030e007424685e509360e9406887550076280a04bc53d1ea2022c246853d176a0f12045c53d091a179416881d70116052c04b8609000e03341108219013e170c2b140cd811614f424682d10bca025c304834303ae03341078f50819b001c2c582d10a0e14f410e8113013e15042b14097891a0b44045814b18c2036c0508097029a033406a85850496050414f812882830b4406685f50116123463080db0296075c06a85850496028404b847b0a7a17940a085c50f6505062f2848d05a227e406685f50116318406d809f0296075c06a81dd0c62005456f85850496028415681a91f46)) (q (ReplayFast.packedGroup 6 0x30ec08a8491051a0a440ac405d8be216542e4841307ea0174809849080bb17942e48bf7181a3e5441588870ea605c202cc5f108260d6c1ae8435009601640ff815d049d01665fb85e51f2a104c2ca804b014a17240f581be809700ec02d80a5201e3fec1fe804b00b20d6c02e900f06b6172420985af1e1e31ec7d5830701b101667fd900f07fa16bc07d835f0be23492025cffb201e0ff4090803b00b602942e484130b5e054c1a9805d060500ee02d80a50b92008420985af00b2048401d81450096054c0798b2300ce1af429f850d0302311407c8b12828b00ec02c8121014a172401084130b5e2f2c21a81010c0617c4161850d039631145fc404b80760164807812100b61b8c7e581e305f22fe4019804b026900ee02c812108261bcc2a28f070dd60ccc01d40678052023431381450b41016603380f30826016421a8e4903e903e62e480210bce17bc2f2842f0a1a0f1c0f6800f1b423d8a02cc06701e61bcc02d80a50b92008420985af0c0617c424584330eea050427880f90976007c18280591e422e4a07cc41302a60d645e4839081e71bcc02d80a50b92008420985af177a05cc5e589310c0617c419680b105860efc0bf407b80422ef45e58603065a0b0c019406780ce104c375810501f1019e29f805b020a029401084130b5e01ec0bb801d003e01346ab814501e612ec03384f303a1019e03d806682ef01ec02d80a50b92104c2d781770eea06ec0fe8f5d097613cc22941fd814a05dc3ba807b020a07461598f26837702940bb807b0b9216bc0e5417780f600ec20985f1086900ee01082c3014a1724209845319e60be41fe8b97007601762f28f9517ed00ee20985af0076017202ac05503e905060a0842e82e30454804800e80f7041440380f9091e05da02dc0a500f61dd402d85cd02e20414159405b82e2029403d8775096a104c08285c9179e016c0e886a50cda02ec35e81ba83a32f3c0b880a500f61dd425a8543020a008416186bd056505c600980a500f61dd425984b50826061408285c9004216bc41a8bbf024a05c424781d1025203e20e8c54300320574161857b099e109a0b8c5af0b920294209807b030a20d409287750a8600840b883f500de0b0c17d417180f616bc2e480a50826061441a81250eea12d45df810300a605c203dc5f12056165469a803f0bca029420985af086a0c8c1e3800f00f606b431b828f06ba3e5467941ad9ede045203dc00f0be2104c2d780fb035a04547d9807a835b003c2ca8637051e1a22082c0a50b92104c2d781ad020a04841db81d105520a8c2f68f5d074104160d68bbd0826392408281f58076040a0d6c5c91c8105fe25d83030283007434d41058b920412052c59d014a3eec0a0414d95762b8c57385d10c190506052826704ca098c2cc85c90042104c2d78f07179610d42018603085d01e639e8078814b0534132826702820234019859905f6140418f826300420f8c052414184c6099413381410b3214fc0d68da705f602ec3a6864d02fd06b6132826300422eb40a681a882830084209848f0a8a05041ee8c7b1aad05fe13382630b32008417d80bb05661b1c0fe414d84ca098c0108057029905ce18d8bca820b390439340f988d62252058c5c9024a03e420f803b02a602c42d5813500fd02c6092803b0b9203e45a7802700360fb4058841f005e04940a9802d0fea12da07cc38d1eb103be01d802f0036009c01685ad099e03ba03fc12504ce00b42e480f90f6d00ee03f803b024a1724016841f02a6099c08285d501f104162e4812504ce1c945ed407f807600bc082838b1f9604942e485af1eb2123c11a801b00fe05cc1d382b282e7107c13386a9022a13ca082c5ad0076006c03f812504ce00bc013802d0b9204141988f590a4a0d1c1fb81730cbe325201dc02f004e00b45fc817f1e6e07d401d801b004e00b4103803f0f4505fe20f812504ce006c01685c908a22be40d6817f12a23eac39984cf17463e520bfc1ad024a17247ac838d044a16b42678b1502fe0452112c02d003606a40d6c1250b923d641f8841f08a2009c016801b01ae00bc5fc800d035a089400682670b9232140b681250b923d641fe8f950bca00147d2886f127108960e18f03046e158201dc02f003600ec20b42078b5a1ac4495420389662b320fec1ff0126024404782b70eee3ab20ddc4b1096a068415986ce819f033c1c840618b9216b41ac81bb00c212c44bf81d7039a004c31c8289052202ec5d1901708a907e60be817b0c223cd20f3c1e70dee04141af8b9708260f320f5c2d300aa14920f3c1e7020907a6016801b1e7a08b2075c0eb1f95079e209887283c317ac2c881dd8c92235a0d7c9d300023bba0cfc29f0a0103ae0168027103607d2074c573010701942e740818956127c0cb8505194100e600081eb0a6200e4040846b03f22212040c1eb0a5e224401c808103d2220a040c0390002079c34785cb056602040c68817080a3aca040c86d156e0b1201cc19f000a07ac297852d03ce078436985cb0b46020443381dd0106218c07580391915020e143833102961a62040c19f000a07ac297800105a2020445a84951f422a6438d8519002a098c15a4081802a40740d980011f421c5c771808303d614b40cf80e910da00140f3868f0102063413a88050a9240141e7408185a2172c40b8081080a) (ReplayFast.packedGroup 6 0x2262728a7c8107011c38c80650b46176460385e115a5011e03285d308be011c04480830b6a01947d080d700ca02240238119031a1dac01d80830ada3e842d1806115e22794074808b12f9035e45c8b0b10760d42023c089007601942e980830b6a3e8422f80d7008e26940398b5a81af2aa4039897c808f104c2d78a0b06b2054c0e681d7024e011c05f874d0939011e20980470fae281a044c0650ba6020c2da8fa10b96204c339808902420d640a981cd1c36106c1a09017017603c406b40f38b5e3c3c3648f49087103a679f871b01d209ba06ec1a70ada15e47f740db88360612067c537098d03360d2846a8187084438c40b58b8a349a054c9f10132255203ec0c3029501e62d2852880e700540328537015201e40ca8231061a01940c6846b1e0e01cc3c885e10bc6237400288d280f3005403285370aa9017e2f384fc809b00ec156804d0096017c01d841300b6029403c801515ce2b6455d84c915bd01e603c88c102560d8a026c05f009a012c01d805b02021bd4052807d00ee0eec55d407d9df60a4c09584551e4201f2052c015155d01e617c852a80bf00ec1568bcb0096104c01d804d00be01e40258bcb1f96195c0a8833880f30324033811f02c60ac419c406788aa0df4228405f8cae2f2c026804b00763c8402f816b02ce0ce440c82b080bf012c32b841317963f2c026803b0042054424e879f00be19b42c98837002a036a02fc657093a0ff401d804b17963f2c0a8804d0e1a005419c812f00be2aba026c03b00b6019c05280f70e62012c01d804d0a560be41b183e5155200542938a41131a278a026c03b00ce0294398813b01fe04543ef8a79017202d402680f7011a012c01084130b5e10d437a86030d5a3c84066844d0d7e00cc1ad80150a3a1a7c56f835f04fa095c3f28078819b164c22582c90791029601d87df14f202d4398804b00420ac409680a50dea1ab47908f6505920ddc08640a580760ac434f812d009614ac17c84550926104c460803b002a1f9456f899b0bb22b8c39d825f15cd019e398808d009600ec0108413014a0ac432b8bcb00ce03ac3718051016a29e4790803302a20be4226859305920dc408640a58e6200ec09e805a810b1ecc10c406786de2f2a025c06700ee012c44a407780760052033c04b00761704155405b802a2252025c04b0de600ec01084130b5e2c8c02d872717961bd430185f901fe019c03b8685010a036436084f1014a08840a087df0b8a0522052cb351732100c398851a810b180c01083530406140411080cf0cc901c63b480710f5d01de2098b230de632ec02d87270c0600ec010836b00ee0d645e586f500ce00546d3807b855a104203bc05b179601dc095839480ef104c59186f31976016c3938603007600841b58bcb0dea019c2fc815308aa114c2c985c106161084042881d03c9019e77d89dd036e0e4422a80b902ad016e02d831b08262c8c010807b0982042c37983c700f601dc02d832b061a104c591804b007600842d78067188a14fc286406788d617042e2806680f70c6c195802100f6141c5fd407b80ee0c6c195841316461bcc01d80210b5e180c21982c30a1a01ec08d8153014a07a42e089c4814b180c6ab81fb016e0f4a03bc05b06360cac2098b23004201dc6e981c880ef012c1958413164616bc37385c50b821bcc08583c70076016c195830d002a019e56f82cd055a275474983830c42082c066405d80661954728405b8de600ec02d861900ba01dc141806680ef0c6c02d861900ba01dc19580210a0e186418d86f300762fe40f88a7914b62f9203bc41316461bcc01d8021177a180c161850d0f4a08cc11f82ef03e235bc019405d80b6186418d84131646012c2d7805d0b8a054c5058f0f02360b6478a849c80bb016c30c832b08262c8c379803b004201745de86570c0601dc22a8fc503521c740bd8f7717ae262a03bc6570c32104c591803b0042127414181a91f5607e202ec05d0d06016c01d8f71014a01dc0ab845506ea005406e40a580b60e5a02ec05b00ba186418d832b08262c8c01d80210cae029422a8fc518ea11d2052c79f0939017602d8131072d016e18d86f300760fdc1c6805b00ba0e3419586f308262c8c1fb831b009600ec01085af18ea02940168387171e11d2052c41316462fe4019811b0269017601d805d014a02f417640a580761bcc1aa805d00ce0d541ac84131646008418d86550c69019e7bb8bd70e72161c10b405d8de60e341fb831b0076016e0b6816916e23d9409a842105cd012e01d85e70de617942f88727078e13f201dc4130b92029402d803b009601742ca8675037d017601d85af014a016c025805900ba172420983d080bb1c9c5e585f100a61dd42b28413100e054a02cc04b0b5e104c2e480a500b600ec02c810500ba09143a9824e80bb14041814059882602942d78059182e00ec02d805d091e0cf402d803b009619d45e5405d80b216bc2e4803b08263c3c02d840d03510166025803b00b6172420985950be2016402e849100ce404c1fa405d8076012c20985f100b61d4c08a805d20260a3480083f480bb00ec02584130be20164052805b00ba00bc3a980310bca16542f785e70b92008427f82db13fa1cd410e83f516fa0a940b8888680bb104c2f8840d0b2a16bc02e806717ee303431b81ac80cf17942ca85c90172))) (q (q (ReplayFast.packedGroup 6 0x25da053caa913a625ec70788fd15ee064c3fd8bfc813b2abc04d8aa90b460f940058051008e1c6434785d9013a14c4053802314e609cc4ec40a78ed6271c55780470e321a3c0d18edf1549027602889d314f640b426c80f7031a36040118f4b061a2bdc719876681372abc2d183e5002a011c38c871b0b1a11e429789d3042200ec57b40898cf22a0c646862280f72fb44e94071808e1c642d185d90bd2177c06e89d280db178c2bc85df174a113c138400d88d6063402387190dda00340d7866e801b11ac0c680470e321a3c03284d904ea003404440638bc226fa02dced11dae119471f402b8b96004e00980510016168c01d8026802704b4028800b007627540098a6e804f2a7c02380230e32063434785d9004e0bcc4e940278002136413a844f014e14c422d80888027062c351400b80a2197400582e7055a07141fd801515be01c4166838f1d32009c26f8e9b07fe161474581d31211002e15680150012014432e85430b5a12c433089670b8a37c409c82e7059a400474c8b0303fe04a41bf841f01da1142004c0510cba150c2d68009001602ec06380c902da126c6d8800f1b4e004c00a82cd055a07041fd8e99004e12c409c837e804f1a0456f84df1d35004e2d686b3013a12c40e1400d8a62113a005c009001612c46f8849d0bca036a005cda700163544259802100a219742a18013002a0b9c00687e3055a2e5c1c740138a860144010865d001600243f180128017369c32e8543001608ac036400b801600240288013813a3e941ba856080130084004400b802a0412004c5430b3a04e47dd84970b3e014432e8009011e009c0158093017602fc136849d00761d1419d81cf1b4e004c00582b3051604d2004c5430b3a125c0c681391f76095c24980511b4e0024156877900761ac414486e503e602d40a2898b00c61614275805a80c7124c24c805b81e2053456f400980b6150c2ce81391f76125c2cc80510cba018c136815b05f604240908009053a05b47d281268013002409940638236039c09b405b9b4e0acc031801300b5018e02d82b30076225420283e880a319742a185ad05a2026c03d80510b3e164c2ce826304d63eec09c815b08d2192c3728a9280a3197416885ad00a2026c0d98cf9019a100430f805108020ff432e82d10b5a026c0d986d900f6124c159809f15be000400a803b0026101403140cd85a218d203dc07b0b5a1974168809b019a167425886d8819b0b4432e8543092e06cc62781c30c623e8a04dc091003200ac05e901f028d01ee02882d10a8601ec00584f9019a026c7ce821d07fa06cc0708560813702d40288da705a2150c00584f9019a03e41108015055a037c56f8b4b013d01ee03d8da700a20b4432e854301f20ab43b0875f027604f40d082510136374445440f98bce19742a185ad01f101ee6d380510bce19742a185ad00f60ab407cd01d04c617244a886b303660dd4090859b068e2be400683d90ac101ee6b28015121101462f3865d0a8616b4028901d04c61acc2cd84b300f604a40928cf280f719742d6854300a2098c2f3901d0d6612c4259859b08ce01ec19a80230e0e003431286151762225203dc54300a2003480e85ad0cba098c2f386b30962105c368405185a219740288c23038a1dc40d94051802a0094168865d0a8601ec4b3800d1aa2119c2cd859d0b1e12cc028825101f2006c383862506be17e4064872f095d03e6259858f0b36026c22b86250c2a03e2028c2d1043208845c881ef00a2115c04dc51503ed01ee2a181491f3a06cc03d80b70196061c04d84b3033e1ce47dd409b9f3a068416886550ff2158203dc1491f3a06cc0c680250a8604bc0c4820f0bf218540a0809b099e0f7c03d409b802a2b7c15683fb022a266c7dd81571136002c3af88f50216026a0abc2ad002a2b7c5c8809f12122d2c348875e82830ab42a1802f1ba210742408f9302820ce2097cf9d03420b4432e85430b5a147c0a3859f0b2616741358dd1033e3eec23486e51ece115c09785151f8a0b2a0a4c1a105a219742d682510412147c2cf85930b3a3eec0a382f90899051e28f859d0b2608b480d81c8828b094c5a584f5043905060178ccd02a104be7f081bc825b2aec2988ae2820b3e8c07cc2ad020a0fea078c0f901e1049e7b6814681f3011c38c868f04de2ba407c4115936e06c4471410d800a2ebc0124105820a2422085c9210a622502082cadf036228ca07cc065153212544e640f1808e1c6434789d709b2129a06ec06501b9033e0cc80ce81df369c074cac7159203a456180ef092a2afc078818d139623fc28489a9156e1c64532800515660e7456240f1959203bc24a8abf0926369c56380e901e2005456085c90046205c002848d187a1cb467740f181d22b245628da7158e168c2ee8ac316323ccc38c40ef9b4e2b1c56480e9158623fc28486c3153103a65628ac90bba272c0788a6501de2b1c00086e1156e14bc0c680e881e32b242ee80f112d614cc6d386e1158d03c656489cb01e2041456084ad1b4e03e40b78ac6820b1f4c0d940f18fa614bc0d98ac081df272c26986150fa62994078896b020a0764298852f15662b040ad866112ce03bc40e4105939606344b3883e81f3065c47f40f18a6607640c6819901d3259c56040d78e7a15fc418407b802a01ea066c3a30e16119a045c0050199) (ReplayFast.packedGroup 6 0x10c2478083008e183c01f404380ca03843078042827b04f40428001091e1c9c379809b061a0aec2888014827b1dac009400180022b62054c001015104e6000889481a30004068413780022b7a099c001057104be0008b68825b000426d4127800221a2092c0010f35048e00087e48233000417841178002199a08ac00107810446000818a821f0004417410b8002266a084c0010b7d041e0008802820b00043d040e5800229ba070c0011491037e000898681bb00044f840cd80022aea061c00113a902be00089c2814f00044db4089800227ea042c00115c5020e0008a4e80f700044a2407780021da2039c001132101c6000897280df00044d5406d80021e02034c00115cd01960008b3080b3000452f404780022d1a021c001150101060008a22807f0004544403980021f0a018c001143100b60008920805700044aa402780022332011c00111c50056000890880230004494400d8bce098c06440018022009c4eb89bb0b96000400a800d0022008c023802700561dac01f865d00121c6436e80ef0f1209ec0ad80490036099c05788af045e01fa015c21513a5009e000800d0022008c3b58e0f01dd009676f80ee8047005402387190d1e168c01583af0efa010c0134011801a000402880230022383c3be401180a2005402387190da60044002809b0092117464580fd13a6019404440238002008c01e80ee80470054131800100a2179c00680470e321a3c011877d129a063413a80f70eea1e8c2c784b500de148c30381b4801b0054000800d00460634038400d802a011c38c85a3010617640028a9e8003000400680250029000600680010322301a012c0470e3600b43e285a3031e1632006c00d0072009422f8030804b00b400080390f8a1e4414a86f3004900e60168702804b016400a400d805a00340128077166d0096006802d084a01ea006c01500023e8438b8ee3001a0b547a78493004a00e402485e50a7e00842e4841b0082021411f80de8083106c0208fa4801b009401c8049000200b4603803b00da003433e82bd00d2224406e80210a0e106c2e485e50a7e04844a88e2f01b612ec3358123069d01a629f80210a0e0994034406d805a0d2a034c001180e008401d85e5001a123403480cd0df602842fb403980ca00b401d8ac0804b00047d087171dc61c6c2d9802d0f8a0b4400a8263004a012480282b50a322092012c06d002a098c002846b004a0b5408983690ac1009600a806d007200142358263203a179c0008fa10e2e3b8c7a784930b92106c06e810517ce0094053835d09020f642af406d802a098c16880011f421c5c77185470d0e401416a804901ba00e4131891709d22542032c45b16fe1c6436e86d3021d010e26c818d023100b600a80e1002a01b403280470e321bb4021818d1dde00b458b80650426011c38c85a30a6a1762036c0470e32010c0c680650dda3bbc4e98065008e1c640c682130421010e235802d802a011c38c86d3005a026c03680c3000a010a036c107002a011c38c868f00e600ec036821101dd038601d8072818701dc039404380920c44077402d802a011c38c8107005a03dc0218efc805b010c03980c30142023408486f3020e005402387190d1e1bb40328eef09b23bf422785e704c600142e4812101c200b4019805d02a207c40dc40438de6041c00a80470e321c6c2d1819700860394297858c8187030c24680490de603bc2f08015008e1c64108810681cb084449340c3802a01940238719020e280c18680e50dda33dc37982310bd2030c49341098de6041c00a80650cd212f40c14107802a011c38c89d30a5e01940418005020d022e3a5804880e701cc4a48015008e1c64347808b08561362045c07301162582083c5a30bb2301c691408b811601242f08015008e1c642d188b70bb1022e25e808a80d701ac14d410581a606a207cc81501dd03d60cc81d4800f001c0a34085800e0212078c007087d03b6003838681cf001c12640e1800e072a06fc0071f0103760038ba281b7001c7ae40d3800e3c3a066c0070c11032600385a0818311044c6815e805b001c0168b150c6603d478240a7803a007c25d40a5800e046c2258676813b123402440898a66255a03cc323066e1a32027c5350bba16440ee80788093369c5ca8ad1139a383c0778015159e011c38c83bd007625b201ec05100fa14ec19886988063012c04d40118a76205c2a78327053e0f2c2fb82a0800f21bc00880070b560ab42d681a507c2318a008c19d0b06162c2d58011047208dc64240118b5a001c54181a5191a182c00883e1170100460038031024216240088153013616b40d2803d18e60e1463b403d8b5a0f82008c5ad000e0044048808d03fe31ec63e8caf17b20804024877f0f061dec2a48d288023067400880d30eb900460088007006316b40d2804f0079004600880070b5a16ac2d781a50f0a0ab463182b906021eea008c0070b1600c44a882390b5a069409085ff0bea16bc2fe85890aba2ec480580891f2e22a42ac80110c4a05d41cc4031800e3fe46268237000e16b42c185af0b12071c0e18277003a00b4018809d052211442298b9706c2029408387b9009e30440608be8814b16bc04e82911e5102762d781170222041a04dcda7155e027404d8aa90b460f9405280470e321a3c2ec8577014e14cc4a58e0f0ed6)) (q (ReplayFast.packedGroup 6 0x4346d38139001e133c2058135002e000c29d8dd1066e2ef42fc810d001a369c5fe8139001e17c408d811f0032006c2fc8e4c803704341a485f90a7637443128137099e102c2f08607066e0c3421280bf1e2a04a42b38f35003e2f5c0a88075010a00fc02d80cf0066026c763401981e23c540a4400f8a76259c4af8625096a12fc1a387071e2a047c0a440039b4e04e400d80190e4e0c8c07f80171b4e00341568003017e032c05c81290f2a0954348875f02a9000e0068da7055a006c00c872706461dac02980170826000c095801d001e37e401180a517f203c40104023811e07fc01b4021802e369c00684130dde04dc7d18043013d003e0068017023e1dac6d382ad003a006c00c8727064603fc0298413016602dc53c80a517f21e5403a80b503ca03c40bd8b8f059d000e0068da7055a006c00c872706461dac00b841300ce003c0118bf9016e29e40be81790006008407681370aae027a011c6910275006e00d80170c9d008600684131182017c236401b801a006c01381010046038c00c8da7010a00a425a86d1011e0082014c019001a006c01387270646047c08080e3082600a40478223089201f45c740299b4e021400c800d0036009c3938323020204ac01185e701c603dc00b8413004200a4134865b00ba0614224844b19b6042409b808b028a00ac01685df012a0372016c39f0132373c699809b1b9500ae6d3802b00de025c06f40218bbe1c9c1918da708262fec3538091020e01241cf802d00da150c010850c805b04142d48612804f038c0b186bb0436031c1698103066e0f0c2ce843d0e0a18145e84023807a006a00fc12f004d007617480028037006c00682e501c60cdc323401b8e4e006600b800d0826180c30384330032006c1c080a30b3a163c25a84b1003a0b945fc81e6803b00342518d1b01b1006e00c80e30866181c301800d00a612242ce87470da1006600b83470866180c24440179b4e0034379804b00360cac5e7902b1e8e005c29d8f1b01ee17e430386cb0952167425984b5031a014c0a781370212042c00e811d0392010400c401d81c61d1c0cd401b8826006c0a98a0b02d600745de86030bf2043403b8148803b006c20981531792263a00dcda7026e0034379804b022a0004099801b00f6177401687ab0181006e099800109561bcc08a8023006214142624019810a029c0158031015e034401a400f811e024c007400d9b4e0032007c0bb01c1003600d800d003a006400f833701b204e2006c139001a03fc007400d8b92104c017801b02420d1c006803b179624c403c812d0fd1003e2e48413005e006c0908347001a403c7fd83fd0ed600e42f880e70cbe01cc21a800f05023db43484039805e006c0908347082617240648257021603dc3b5803b00720bec1c0818d02121104061403989ee1cf4082402f80362f3c81585f1021a00bc7fd900f01fe0ff41a9814901760312017c01b00c22f3c03f8102803701142fc8663008a04342f885c90826006c13280db02723fec807895107fa05b40a4401b808a00ec2f885c9082603cc022810d0c0e011c00d826302723fec0178cf9069100be01c802f01b202c4075401b821a11cc09181411ff6006c017816505660eca023c045091e00ec0238cdb01562f2a023c03b02660114247803b022a000408685e10c0e011c01584410f5600b2023c69f0bc2011c07282631e46077c3ad80cc808f04540a18d9903b202a201cc045091e0434303803b011e00a400c808d203e06ac023806d0072041c08783f2808f4064022cbbd008a1c9c1f88054808b013c0008bbd0076104c08b805702721c9c7fd8121201e040417c804707de030c6d08a0900da0112023c04f177a00ec0d28131026609fc02380a080af013c08b8001177a1c9c02a87bd026e12ac186803b0de6045402b404f80761a7c0008bbd01ee02043798727061a01543de8ffb026e124c04380f500de037c092804e810f00ec0158031010e0212040c5e7010204140508138810300ec34f80810bce01b405081268103000420985370332132c044407b80b2020403d41478b362ec2020c5a900821c4a044c10b0b1901ce1fc81468023022403981930021033e6be83791a71017e1fb805e805b16940f04027805a009c3a8802280cb037406f80650bba033a0aacda70029026e1b9809a82a3142c04d414d8a22026a0a5c45901350526230849c828f11840db414588c20ed20a0c4611f19048e23081548093121c024410d8916012207dc41b0091039e2f280488017369c005407d80a201f2070cc5f0939028607380fa8027004c0914095931a0382041c2bb010901ae187809a80af04cc2c8404783fe00e40428001008e0412021c2d70135010612d8259008100ce1dc839b073e01243f6806a800b001409e800500a20132002c08300860b440288507000a3eac28081f9029600cc050805707ad010e0428051000212b429782d11782001402485e1008614fc125821f012a03bc204810d0282095c2c080690b7603520a0c25105a2147a086cbc104c63c8c2f5813f0c8a04440b04043810614fc1688043041a0b0408683db0bf20214028800103be076c2ae408380a2048c04285df0d3e0334000858d0daa030c189804d01dd010e0428051000212b4297869f03be010c04240778aa61572023c80900ed010e102823c807f) (q (ReplayFast.packedGroup 4 0x24000853900e1000600080cc8013004c000c009000214bc0424009800e003444d8139001600240a3400d800e014407480e5018603f40a580c304b6001c004800b0a5a0afc056809d01f60c3466f86611c2d001600280fb00a2042c00180690002021429780c3001a03bc08880d6801b021429785a50bd619243948ee30186044458881390942097c09b83592016327406a4005800a00340344005827a0012006c05100020214297800f027e042c2d287291e8a03e2002c005001a098c08981df001e04fc0288001010a0334297846e801b003c09f805100020214297810b0b4a030c00181110bd6003424a86491b46018a007c00300a20004042852f000a030c16882c904ae169408585eb0c920444138400d931a0162003c0c3000e0034085800f010a14cc038400f8b52000c2ed873d088219042bf818d002210a4216400d8266042c08c8440800f0444001cda70006000400b8007029a0052003c0071b4e000c0008f07061a020a003cda70006005c026800100ca01ac6d3800301060002001c00317960cdc29d8dd10006005c6d38bbd0bf2043409c800f099e102c00c85c51be2001c5f18148800f005c001853b1ba22ef42fc810d001e17c420980d30c0e0034228844d014a024405e800705c900660018bbd0bf2005c29d8dd1066e) (ReplayFast.packedGroup 0 0x369c0018bc1000a000403485dd0bd6192407280250185001600280068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32856 : (runProg 6 (evenMask 217) (s32856,get4 s32856 0) p32856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h48 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u16 (R u14 Z762 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z771 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z773 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z774 14) 16) 48)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have good : Claims4 f s32856 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z5392 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z6148,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),(R (R Z7133 u28 28) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4812 u12 12) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1360,Z5540,Z1360,Z1360⟩,⟨Z2342,Z6400,Z2342,Z2342⟩,⟨Z3530,(R Z7673 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z481,(R (R (R Z5119 u32 32) u84 84) u96 96),Z481,Z481⟩,⟨(R u65 Z1698 65),Z5693,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6644,Z2668,Z2668⟩,Z3803⟩,⟨⟨(R u65 Z849 65),Z5262,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R u57 Z2948 57),Z6887,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R Z5427 u117 117),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R Z6196 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7251 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z292,(R Z4849 u12 12),Z292,Z292⟩,⟨Z1390,(R Z5586 u127 127),Z1390,Z1390⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6464,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3594,(R (R Z7743 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u107 Z529 107),(R Z5146 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨Z2738,(R (R Z6694 u108 108) u116 116),Z2738,Z2738⟩,Z3863⟩,⟨⟨Z909,(R Z5303 u117 117),Z909,Z909⟩,⟨Z1885,(R Z6012 u104 104),Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6923,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4751 u12 12) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),Z5452,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2228 107),Z6252,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,Z7490,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1484,(R (R Z5611 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2576,(R Z6534 u28 28),Z2576,Z2576⟩,⟨Z3674,(R Z7809 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5188 u84 84) u117 117),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1763,(R Z5782 u127 127),Z1763,Z1763⟩,⟨(R u126 Z2815 126),(R Z6801 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩,⟨⟨(R Z964 u84 84),(R (R Z5336 u90 90) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z6060,Z1934,Z1934⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6993 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4773 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5509 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6360,Z2295,Z2295⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5083 u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1590,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1590,Z1590⟩,⟨Z2623,(R Z6586 u108 108),Z2623,Z2623⟩,Z3738⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5222 u32 32) u96 96),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1818,(R Z5862 u127 127),Z1818,Z1818⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z6841 u28 28),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,(R Z4160 u84 84)⟩,⟨⟨Z1032,(R (R Z5359 u90 90) u117 117),Z1032,Z1032⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7059,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4566,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z5403 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z6160,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3210 126),(R Z7143 u116 116),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4826 u12 12) u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z5549,Z1369,Z1369⟩,⟨Z2347,Z6416,Z2347,Z2347⟩,⟨Z3545,(R (R Z7683 u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),Z5700,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,(R Z6654 u104 104),Z2675,Z2675⟩,Z3809⟩,⟨⟨(R u65 Z856 65),(R Z5267 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,Z5982,Z1838,Z1838⟩,⟨(R u121 Z2952 121),Z6892,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4264 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u46 46),Z6212,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,(R (R Z7288 u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z297 u78 78),(R Z4860 u12 12),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1430,(R (R Z5592 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2507,(R Z6478 u108 108),Z2507,Z2507⟩,⟨Z3610,(R Z7753 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z540,(R Z5155 u84 84),Z540,Z540⟩,⟨Z1751,(R Z5743 u117 117),Z1751,Z1751⟩,⟨Z2744,(R Z6710 u116 116),Z2744,Z2744⟩,Z3873⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5309 u117 117) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1898,(R Z6022 u116 116),Z1898,Z1898⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6928 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4755 u12 12) u32 32) u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z5462,Z1182,Z1182⟩,⟨(R u107 Z2234 107),Z6262,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3422,(R Z7499 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R Z5068 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1496,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1496,Z1496⟩,⟨Z2584,(R Z6544 u28 28),Z2584,Z2584⟩,⟨Z3689,(R (R Z7823 u104 104) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z638,(R (R (R Z5195 u32 32) u90 90) u96 96),Z638,Z638⟩,⟨Z1788,Z5823,Z1788,Z1788⟩,⟨Z2836,Z6807,Z2836,Z2836⟩,(R Z4008 u12 12)⟩,⟨⟨Z969,(R (R (R Z5341 u32 32) u90 90) u96 96),Z969,Z969⟩,⟨(R Z1948 u46 46),Z6070,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4782 u12 12),Z141,Z141⟩,⟨(R u121 Z1279 121),(R (R Z5515 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2316 u46 46),Z6370,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3498,(R (R Z7592 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z5090 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5653,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2652,Z6600,Z2652,Z2652⟩,Z3759⟩,⟨⟨(R u71 Z748 71),(R (R Z5236 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1822,Z5902,Z1822,Z1822⟩,⟨(R u57 Z2935 57),(R Z6858 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4184 u84 84)⟩,⟨⟨Z1047,(R Z5365 u90 90),Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z6114,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3181 62),(R Z7064 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4468 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z5410 u90 90),Z1113,Z1113⟩,⟨(R Z2105 u43 43),Z6178,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3233 u64 64),(R Z7159 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4832 u12 12) u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R (R Z2396 u78 78) u112 112),(R Z6434 u108 108),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3566,(R Z7734 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z515 u12 12) u15 15) u43 43),(R Z5132 u84 84),(R (R (R Z515 u12 12) u15 15) u43 43),(R (R (R Z515 u12 12) u15 15) u43 43)⟩,⟨Z1726,(R Z5707 u127 127),Z1726,Z1726⟩,⟨Z2682,Z6672,Z2682,Z2682⟩,Z3833⟩,⟨⟨Z873,Z5275,Z873,Z873⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5992 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2956 121),(R Z6897 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4692 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u15 15),(R Z4866 u12 12),(R (R (R u7 Z317 7) u8 8) u15 15),(R (R (R u7 Z317 7) u8 8) u15 15)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5597 u32 32) u96 96) u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u121 Z2535 121),(R Z6488 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R (R Z7762 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z586,(R (R Z5171 u84 84) u127 127),Z586,Z586⟩,⟨Z1755,(R Z5752 u127 127),Z1755,Z1755⟩,⟨(R u62 Z2780 62),(R Z6721 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3877⟩,⟨⟨Z926,(R Z5317 u90 90),Z926,Z926⟩,⟨(R Z1920 u117 117),Z6032,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3018,Z6953,Z3018,Z3018⟩,(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4760 u12 12) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1212 120),(R Z5472 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6276 u104 104),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3428,(R Z7520 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5073 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1535 126),(R (R Z5630 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2605,(R (R Z6552 u28 28) u104 104),Z2605,Z2605⟩,⟨Z3707,(R (R Z7838 u108 108) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z647 u78 78),(R Z5202 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1792,Z5830,Z1792,Z1792⟩,⟨(R Z2848 u56 56),(R Z6816 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4123 u84 84)⟩,⟨⟨Z976,(R (R (R Z5347 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨Z1959,(R Z6082 u104 104),Z1959,Z1959⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7025 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4793 u12 12) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5520 u32 32) u96 96) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2323,Z6380,Z2323,Z2323⟩,⟨Z3506,(R (R Z7625 u104 104) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z430 65),(R Z5097 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1659,(R Z5662 u127 127),Z1659,Z1659⟩,⟨Z2658,(R Z6614 u108 108),Z2658,Z2658⟩,Z3780⟩,⟨⟨Z811,(R (R (R Z5243 u32 32) u96 96) u117 117),Z811,Z811⟩,⟨Z1826,Z5942,Z1826,Z1826⟩,⟨(R u57 Z2940 57),(R Z6865 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4215⟩,⟨⟨Z1054,(R Z5371 u90 90),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6122,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3198 126),Z7088,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4582,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R (R Z5417 u90 90) u127 127),Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z6186,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R (R Z7168 u108 108) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u14 Z267 14),(R Z4838 u12 12),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1385,(R Z5576 u127 127),Z1385,Z1385⟩,⟨(R u107 Z2438 107),Z6452,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3574,(R (R Z7739 u28 28) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z522,(R Z5138 u84 84),Z522,Z522⟩,⟨Z1739,Z5715,Z1739,Z1739⟩,⟨Z2722,(R (R Z6684 u104 104) u116 116),Z2722,Z2722⟩,Z3859⟩,⟨⟨Z882,Z5298,Z882,Z882⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6002,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6918,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4707 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z5444,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2186 u108 108),Z6238,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,(R (R Z7357 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4897 u12 12) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5604 u32 32) u96 96) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),Z6512,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7770,Z3651,Z3651⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5182 u84 84) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨(R u62 Z2792 62),(R Z6777 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩,⟨⟨Z942,(R (R Z5326 u90 90) u127 127),Z942,Z942⟩,⟨Z1924,Z6040,Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R Z6972 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4766 u12 12) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5502 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2253 48),(R Z6288 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3452,(R Z7550 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5077 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5641 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2611,Z6572,Z2611,Z2611⟩,⟨Z3715,(R (R Z7851 u108 108) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5211,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u107 Z1799 107),Z5855,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 Z2908 120),(R Z6829 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4144 u84 84)⟩,⟨⟨Z983,(R Z5352 u90 90),Z983,Z983⟩,⟨(R Z1973 u104 104),(R Z6094 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7051 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4800 u12 12) u32 32) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1352,Z5526,Z1352,Z1352⟩,⟨Z2332,Z6390,Z2332,Z2332⟩,⟨Z3522,Z7637,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z446 14),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),Z6632,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3794⟩,⟨⟨(R u65 Z840 65),Z5253,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z5962,Z1830,Z1830⟩,⟨(R u57 Z2944 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4233⟩,⟨⟨(R Z1074 u117 117),(R (R Z5378 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2018 71),Z6138,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3202 126),Z7106,(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1100 u30 30),(R (R Z5393 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u48 Z2041 48),(R Z6150 u104 104),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z3207 126),(R Z7134 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z194,(R (R (R Z4813 u12 12) u32 32) u96 96),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z5541 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2344,Z6404,Z2344,Z2344⟩,⟨Z3531,Z7675,Z3531,Z3531⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5121 u32 32) u84 84) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R Z5694 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R Z6646 u116 116),Z2669,Z2669⟩,Z3805⟩,⟨⟨(R u65 Z851 65),Z5263,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1835,Z5976,Z1835,Z1835⟩,⟨(R u121 Z2949 121),Z6888,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4635 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R (R Z7255 u28 28) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z294 u78 78),(R Z4851 u12 12),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1391,(R (R Z5587 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6468,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3595,(R (R Z7746 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u107 Z532 107),(R Z5151 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1746,(R Z5739 u117 117),Z1746,Z1746⟩,⟨Z2740,(R Z6700 u108 108),Z2740,Z2740⟩,Z3864⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5305,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z6014 u108 108),Z1888,Z1888⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6925,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4316⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4752 u12 12) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z5453 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2230 107),(R Z6254 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z5062 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1487,(R (R Z5612 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2579,(R Z6536 u28 28),Z2579,Z2579⟩,⟨Z3675,(R (R Z7810 u104 104) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1764,(R Z5784 u117 117),Z1764,Z1764⟩,⟨(R u126 Z2816 126),Z6803,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩,⟨⟨(R Z966 u84 84),(R Z5338 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z6062 u28 28),Z1937,Z1937⟩,⟨(R u121 Z3048 121),(R Z6994 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4774 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2308,(R Z6362 u28 28),Z2308,Z2308⟩,⟨Z3488,(R Z7586 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5086 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1591,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1591,Z1591⟩,⟨Z2632,(R Z6588 u108 108),Z2632,Z2632⟩,Z3739⟩,⟨⟨(R u71 Z742 71),Z5224,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R Z5864 u117 117),Z1819,Z1819⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,(R Z4167 u84 84)⟩,⟨⟨Z1041,(R Z5361 u90 90),Z1041,Z1041⟩,⟨(R u7 Z1981 7),Z6104,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7061,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4568,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1104,(R (R Z5404 u90 90) u117 117),Z1104,Z1104⟩,⟨(R u57 Z2091 57),(R Z6162 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3230,Z7149,Z3230,Z3230⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4827 u12 12) u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1370,(R Z5550 u127 127),Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6424,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z7688 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1706,(R Z5701 u127 127),Z1706,Z1706⟩,⟨Z2676,(R Z6656 u104 104),Z2676,Z2676⟩,Z3823⟩,⟨⟨Z859,Z5271,Z859,Z859⟩,⟨Z1844,Z5984,Z1844,Z1844⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4679 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u46 46),(R Z6214 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,Z7308,Z3352,Z3352⟩⟩,⟨⟨(R Z298 u78 78),(R Z4862 u12 12),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5593 u32 32) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2509 57),(R Z6480 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R (R Z7754 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z574,(R (R Z5156 u84 84) u127 127),Z574,Z574⟩,⟨Z1752,Z5745,Z1752,Z1752⟩,⟨Z2745,(R Z6712 u116 116),Z2745,Z2745⟩,Z3874⟩,⟨⟨(R Z915 u90 90),(R Z5312 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1899,(R Z6024 u116 116),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6931,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4756 u12 12) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1203 u8 8) u32 32),Z5467,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨(R u107 Z2235 107),Z6264,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3424,Z7500,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5069 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1497,(R (R Z5626 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2585,(R Z6546 u28 28),Z2585,Z2585⟩,⟨Z3691,(R (R Z7825 u104 104) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z641,(R Z5196 u90 90),Z641,Z641⟩,⟨(R Z1789 u43 43),(R Z5824 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2837,(R Z6808 u28 28),Z2837,Z2837⟩,(R Z4010 u12 12)⟩,⟨⟨Z971,(R (R (R Z5342 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨(R Z1949 u46 46),Z6076,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3071,Z7016,Z3071,Z3071⟩,(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4785 u12 12) u90 90),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2318 u46 46),Z6372,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3501,(R (R Z7593 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z424 65),(R Z5091 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5658,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2655,Z6604,Z2655,Z2655⟩,Z3763⟩,⟨⟨(R u71 Z749 71),(R (R Z5237 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1823,Z5926,Z1823,Z1823⟩,⟨(R u57 Z2936 57),(R Z6859 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨Z1049,(R Z5367 u90 90),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6115,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7067,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4574 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5411 u90 90) u127 127),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6180,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3234 u64 64),(R Z7164 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4834 u12 12) u32 32) u96 96) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1376,(R Z5565 u127 127),Z1376,Z1376⟩,⟨Z2401,Z6440,Z2401,Z2401⟩,⟨Z3568,(R Z7735 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u43 43),(R Z5133 u84 84),(R (R (R Z518 u12 12) u15 15) u43 43),(R (R (R Z518 u12 12) u15 15) u43 43)⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨Z2686,(R (R Z6674 u104 104) u108 108),Z2686,Z2686⟩,Z3837⟩,⟨⟨Z875,(R Z5276 u127 127),Z875,Z875⟩,⟨(R (R Z1867 u104 104) u116 116),Z5996,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4695 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R (R Z5441 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R Z6226 u116 116),Z2180,Z2180⟩,⟨Z3359,(R Z7338 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4867 u12 12) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5598 u32 32) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2541 121),Z6492,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z593 u80 80),(R Z5178 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,⟨(R u62 Z2781 62),Z6725,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩,⟨⟨Z938,(R Z5321 u90 90),Z938,Z938⟩,⟨(R Z1921 u117 117),Z6034,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3019 57),(R Z6955 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4762 u12 12) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 Z1224 120),Z5486,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6278 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3430,(R Z7522 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5074 u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z5631 u32 32) u96 96) u127 127),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2607 u116 116),(R (R Z6554 u28 28) u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3708,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5204 u90 90) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u107 Z1793 107),(R Z5833 u117 117),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 Z2857 120),Z6817,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4124 u84 84)⟩,⟨⟨Z977,(R (R (R (R Z5348 u32 32) u90 90) u96 96) u117 117),Z977,Z977⟩,⟨Z1968,(R Z6086 u108 108),Z1968,Z1968⟩,⟨(R (R Z3097 u28 28) u64 64),Z7026,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4794 u12 12) u90 90),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1312 u28 28),Z5521,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2325,(R Z6382 u104 104),Z2325,Z2325⟩,⟨Z3517,(R (R Z7628 u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5098 u84 84) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1663 1),Z5666,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,Z6620,Z2659,Z2659⟩,Z3784⟩,⟨⟨(R u1 Z814 1),(R (R Z5245 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R u57 Z2941 57),(R Z6867 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4223⟩,⟨⟨Z1070,(R (R Z5372 u90 90) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3199 126),(R Z7090 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z5418 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6188,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R Z7170 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z270 u8 8),(R Z4839 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1387,(R Z5577 u117 117),Z1387,Z1387⟩,⟨(R u107 Z2440 107),(R Z6454 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3589,(R Z7740 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u107 Z523 107),(R Z5142 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1740,(R Z5716 u127 127),Z1740,Z1740⟩,⟨Z2723,(R Z6688 u104 104),Z2723,Z2723⟩,Z3860⟩,⟨⟨Z885,(R Z5299 u117 117),Z885,Z885⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6919,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4708 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1165 71),Z5446,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6240,Z2187,Z2187⟩,⟨Z3380,(R (R Z7360 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4903 u12 12) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1470 u30 30),(R (R Z5606 u32 32) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2556 u117 117),(R Z6516 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,(R Z7780 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5183 u84 84) u117 117),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1760,(R Z5778 u127 127),Z1760,Z1760⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6793,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3882⟩,⟨⟨Z943,(R (R (R Z5327 u32 32) u90 90) u96 96),Z943,Z943⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u57 Z3031 57),Z6976,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4767 u12 12) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5504 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2254 48),Z6292,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3454,(R (R Z7559 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5078 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R Z2612 u116 116),Z6576,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3733⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5212,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u107 Z1805 107),(R Z5856 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u120 Z2913 120),(R Z6837 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R Z4148 u84 84)⟩,⟨⟨Z986,(R Z5353 u90 90),Z986,Z986⟩,⟨(R Z1974 u104 104),(R Z6096 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3124,Z7054,Z3124,Z3124⟩,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨Z189,(R Z4802 u12 12),Z189,Z189⟩,⟨Z1353,(R Z5528 u117 117),Z1353,Z1353⟩,⟨Z2334,Z6392,Z2334,Z2334⟩,⟨Z3524,(R Z7643 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z457 14),(R Z5113 u84 84),(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u65 Z1692 65),(R Z5671 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z6634 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3795⟩,⟨⟨(R u65 Z843 65),(R Z5254 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z5964,Z1831,Z1831⟩,⟨(R u57 Z2945 57),(R (R Z6879 u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4236⟩,⟨⟨(R Z1075 u117 117),(R Z5380 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),Z6142,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R Z7126 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4552 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1101 u30 30),(R Z5395 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6154 u108 108),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u126 Z3208 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4815 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),Z5545,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3533,(R Z7676 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5122 u32 32) u84 84) u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2670,(R Z6648 u116 116),Z2670,Z2670⟩,Z3806⟩,⟨⟨(R u65 Z853 65),(R Z5264 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1836,Z5978,Z1836,Z1836⟩,⟨(R u121 Z2950 121),Z6889,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4636 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),(R (R Z5431 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6202,Z2136,Z2136⟩,⟨Z3328,(R Z7263 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z295 u78 78),(R Z4853 u12 12),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1392,(R (R Z5588 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6472,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3596,(R (R Z7749 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u107 Z535 107),(R Z5152 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1749,Z5741,Z1749,Z1749⟩,⟨Z2741,(R Z6704 u116 116),Z2741,Z2741⟩,Z3866⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5306 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z6016 u108 108),Z1893,Z1893⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6926,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4753 u12 12) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),Z5454,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2232 107),(R Z6256 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,(R Z7496 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R Z5063 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1490,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1490,Z1490⟩,⟨Z2581,(R Z6538 u28 28),Z2581,Z2581⟩,⟨Z3677,(R (R Z7813 u108 108) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5192 u84 84) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1765,(R (R Z5785 u117 117) u127 127),Z1765,Z1765⟩,⟨(R u126 Z2818 126),(R Z6804 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3918⟩,⟨⟨(R Z967 u84 84),(R (R Z5339 u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u46 46),(R Z6064 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6995 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4776 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6363 u28 28),Z2310,Z2310⟩,⟨Z3489,(R Z7588 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u96 96),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2635,Z6592,Z2635,Z2635⟩,Z3754⟩,⟨⟨(R u71 Z745 71),(R Z5231 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R (R Z5865 u117 117) u127 127),Z1820,Z1820⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R (R Z6844 u28 28) u108 108),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,(R Z4171 u84 84)⟩,⟨⟨Z1044,(R (R Z5362 u90 90) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6106,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7062,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4570,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R Z5406 u90 90),Z1105,Z1105⟩,⟨(R u57 Z2093 57),Z6168,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3231,(R Z7156 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4828 u12 12) u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,Z5560,Z1372,Z1372⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3563,(R (R Z7695 u28 28) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z493,(R Z5127 u84 84),Z493,Z493⟩,⟨Z1712,(R Z5703 u117 117),Z1712,Z1712⟩,⟨Z2680,Z6664,Z2680,Z2680⟩,Z3825⟩,⟨⟨Z864,Z5272,Z864,Z864⟩,⟨Z1848,Z5988,Z1848,Z1848⟩,⟨(R u121 Z2954 121),Z6895,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4680 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2161 u46 46),(R Z6216 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,Z7332,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z310 7),(R Z4863 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5594 u32 32) u96 96) u117 117),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u57 Z2512 57),Z6484,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R (R Z7757 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z575,(R (R Z5168 u84 84) u117 117),Z575,Z575⟩,⟨Z1753,(R Z5748 u117 117),Z1753,Z1753⟩,⟨Z2772,Z6713,Z2772,Z2772⟩,Z3875⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1902,Z6028,Z1902,Z1902⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6947,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4757 u12 12) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5468,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6268,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3425,Z7506,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R Z5071 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1498,(R (R Z5627 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2586,(R Z6548 u28 28),Z2586,Z2586⟩,⟨Z3696,(R (R Z7828 u108 108) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z644,(R Z5197 u90 90),Z644,Z644⟩,⟨(R Z1790 u43 43),Z5826,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2839,(R Z6813 u104 104),Z2839,Z2839⟩,(R Z4012 u12 12)⟩,⟨⟨Z973,(R (R (R Z5344 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R Z1950 u46 46),Z6078,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3092 u64 64),(R Z7020 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R (R Z4786 u12 12) u32 32) u90 90) u96 96),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1282 u90 90),(R (R (R Z5517 u32 32) u96 96) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2319 u46 46),Z6376,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3503,(R (R Z7595 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z427 65),(R Z5092 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5659 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2656,(R Z6610 u104 104),Z2656,Z2656⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R (R Z5239 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1824,Z5930,Z1824,Z1824⟩,⟨(R u57 Z2938 57),(R Z6861 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4211⟩,⟨⟨Z1050,(R Z5368 u90 90),Z1050,Z1050⟩,⟨(R u7 Z1992 7),Z6118,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3195 126),(R Z7085 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4575 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R (R Z5413 u90 90) u117 117),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6182,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7165 u104 104) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z247,(R (R (R Z4836 u12 12) u32 32) u96 96),Z247,Z247⟩,⟨Z1381,(R Z5573 u117 117),Z1381,Z1381⟩,⟨(R u48 Z2404 48),(R Z6444 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3569,(R (R Z7736 u28 28) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R (R Z5134 u84 84) u117 117),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1732,Z5712,Z1732,Z1732⟩,⟨(R Z2689 u56 56),(R Z6680 u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3854⟩,⟨⟨Z877,(R Z5288 u117 117),Z877,Z877⟩,⟨(R (R Z1868 u108 108) u116 116),Z5998,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2958 121),Z6900,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4696 u117 117),Z35,Z35⟩,⟨(R u71 Z1158 71),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2183 u108 108),(R Z6228 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3372,(R Z7341 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),(R Z4877 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,(R (R Z5602 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z6500,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R (R Z7765 u28 28) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R (R Z5179 u84 84) u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R u62 Z2789 62),Z6732,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3879⟩,⟨⟨Z940,(R Z5322 u90 90),Z940,Z940⟩,⟨(R Z1922 u117 117),Z6036,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3020 57),Z6956,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4763 u12 12) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5495 u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6280 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3443,(R (R Z7527 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1553,(R (R Z5638 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2608 u116 116),(R Z6560 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3710,(R (R Z7848 u104 104) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R Z650 u78 78),(R Z5206 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u107 Z1796 107),(R (R Z5834 u117 117) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u120 Z2858 120),(R Z6819 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z980,(R (R (R Z5350 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨(R Z1971 u104 104),Z6090,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7029 u104 104) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,(R (R Z4797 u12 12) u90 90),Z182,Z182⟩,⟨(R (R Z1314 u28 28) u30 30),Z5522,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2326,(R Z6384 u104 104),Z2326,Z2326⟩,⟨Z3519,(R Z7630 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z436,(R Z5100 u84 84),Z436,Z436⟩,⟨(R u1 Z1666 1),Z5667,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),(R Z6622 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3789⟩,⟨⟨(R u1 Z817 1),Z5247,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R u57 Z2942 57),(R Z6872 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4231⟩,⟨⟨(R Z1072 u117 117),(R Z5376 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),Z6134,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),Z7092,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4628,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,Z5420,Z1126,Z1126⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6192,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,(R Z7172 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z286,(R Z4844 u12 12),Z286,Z286⟩,⟨Z1388,(R Z5582 u117 117),Z1388,Z1388⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6456 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3591,(R Z7741 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z525,(R Z5143 u84 84),Z525,Z525⟩,⟨Z1741,Z5730,Z1741,Z1741⟩,⟨Z2729,(R Z6690 u108 108),Z2729,Z2729⟩,Z3861⟩,⟨⟨Z887,Z5301,Z887,Z887⟩,⟨Z1877,Z6008,Z1877,Z1877⟩,⟨(R u121 Z2962 121),Z6920,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4716 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1167 71),Z5448,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2188 u108 108),Z6244,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3382,(R Z7381 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5057 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1472 u30 30),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,Z6524,Z2560,Z2560⟩,⟨Z3663,(R (R Z7792 u108 108) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5185 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1761,(R Z5779 u117 117),Z1761,Z1761⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6795,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3883⟩,⟨⟨Z958,(R Z5328 u90 90),Z958,Z958⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨(R u57 Z3033 57),Z6986,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4768 u12 12) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5505 u117 117) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,Z6352,Z2256,Z2256⟩,⟨Z3455,(R Z7564 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5080 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2613,Z6580,Z2613,Z2613⟩,Z3735⟩,⟨⟨(R u14 Z657 14),Z5216,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u107 Z1808 107),(R Z5858 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R Z6839 u28 28),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,(R Z4150 u84 84)⟩,⟨⟨Z989,(R Z5357 u90 90),Z989,Z989⟩,⟨Z1975,Z6098,Z1975,Z1975⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7056,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R (R Z4454 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4803 u12 12),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1358,Z5532,Z1358,Z1358⟩,⟨Z2336,(R Z6394 u116 116),Z2336,Z2336⟩,⟨Z3525,(R (R Z7650 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u65 Z1694 65),Z5681,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R Z6636 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3800⟩,⟨⟨(R u65 Z845 65),(R Z5257 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R Z6881 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4239 u117 117)⟩,⟨⟨Z1076,(R (R Z5381 u90 90) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z6144,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R Z7128 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4560,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1102 u30 30),(R (R Z5396 u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨(R u126 Z3209 126),(R Z7136 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4816 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z5547 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,(R Z6410 u28 28),Z2346,Z2346⟩,⟨Z3534,(R (R Z7680 u104 104) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1703 65),(R Z5698 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z6652,Z2674,Z2674⟩,Z3808⟩,⟨⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R u121 Z2951 121),(R Z6891 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4646 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z6208,Z2151,Z2151⟩,⟨Z3341,(R (R Z7285 u104 104) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z296,(R Z4854 u12 12),Z296,Z296⟩,⟨Z1393,(R (R Z5590 u32 32) u96 96),Z1393,Z1393⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6476 u104 104),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3609,(R (R Z7752 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5153 u84 84) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1750,(R Z5742 u127 127),Z1750,Z1750⟩,⟨Z2743,Z6708,Z2743,Z2743⟩,Z3868⟩,⟨⟨(R Z913 u84 84),(R Z5308 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6927 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4320 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4754 u12 12) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),Z5458,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2233 107),Z6260,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3390,Z7498,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R Z5067 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1495,(R (R Z5615 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2582,(R Z6542 u28 28),Z2582,Z2582⟩,⟨Z3679,(R Z7821 u116 116),Z3679,Z3679⟩⟩,⟨⟨Z637,(R Z5193 u90 90),Z637,Z637⟩,⟨(R Z1787 u43 43),(R Z5788 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,Z6805,Z2825,Z2825⟩,(R (R Z3988 u12 12) u90 90)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5340 u32 32) u90 90) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1946 u46 46),Z6068,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z3059 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4778 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6368,Z2313,Z2313⟩,⟨Z3491,(R Z7591 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2651,(R Z6596 u116 116),Z2651,Z2651⟩,Z3756⟩,⟨⟨(R u71 Z746 71),(R (R Z5235 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1821,(R (R Z5871 u117 117) u127 127),Z1821,Z1821⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z1046,(R Z5363 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6108,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7063 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4571,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R (R Z5407 u90 90) u127 127),Z1108,Z1108⟩,⟨(R u57 Z2100 57),Z6172,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3232 u64 64),Z7157,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4830 u12 12) u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R Z5562 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2391 126),(R Z6432 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,(R Z7733 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5128 u84 84),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1724,(R (R Z5704 u117 117) u127 127),Z1724,Z1724⟩,⟨Z2681,(R Z6668 u116 116),Z2681,Z2681⟩,Z3830⟩,⟨⟨Z869,(R Z5273 u117 117),Z869,Z869⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5990 u28 28),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6896 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u46 46),(R Z6218 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z7335,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4864 u12 12) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5596 u32 32) u96 96),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6486 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z580,(R Z5170 u84 84),Z580,Z580⟩,⟨Z1754,(R (R Z5749 u117 117) u127 127),Z1754,Z1754⟩,⟨(R u62 Z2777 62),Z6715,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3876⟩,⟨⟨Z917,(R Z5315 u90 90),Z917,Z917⟩,⟨Z1919,Z6030,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4758 u12 12) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1207 u8 8) u32 32) u56 56),Z5471,(R (R (R Z1207 u8 8) u32 32) u56 56),(R (R (R Z1207 u8 8) u32 32) u56 56)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6272,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3427,(R Z7512 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5072 u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1499,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1499,Z1499⟩,⟨Z2596,(R (R Z6550 u28 28) u104 104),Z2596,Z2596⟩,⟨Z3706,(R (R Z7835 u104 104) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R Z646 u78 78),(R Z5198 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1791 u43 43),(R Z5827 u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2840,Z6815,Z2840,Z2840⟩,(R (R Z4036 u12 12) u117 117)⟩,⟨⟨Z974,(R (R (R Z5346 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨Z1957,Z6080,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7023 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4791 u12 12) u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5519 u32 32) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z428 65),(R Z5096 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u127 127),Z5661,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2657,(R Z6612 u104 104),Z2657,Z2657⟩,Z3778⟩,⟨⟨(R Z754 u80 80),(R (R Z5241 u32 32) u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1825,(R Z5934 u104 104),Z1825,Z1825⟩,⟨(R u57 Z2939 57),(R Z6864 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4212⟩,⟨⟨Z1051,(R (R Z5369 u90 90) u117 117),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3197 126),Z7087,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4576 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1123,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7166 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u14 Z265 14),(R (R (R (R Z4837 u12 12) u32 32) u96 96) u127 127),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R (R Z2427 u15 15) u43 43),Z6448,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3570,(R (R Z7737 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z520,(R Z5136 u84 84),Z520,Z520⟩,⟨Z1735,(R Z5713 u117 117),Z1735,Z1735⟩,⟨(R Z2692 u56 56),(R (R Z6682 u104 104) u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3858⟩,⟨⟨Z879,Z5290,Z879,Z879⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6000,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2959 121),(R Z6915 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4703,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),Z5443,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2185 u108 108),Z6232,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,(R Z7353 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),(R Z4896 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1461,(R (R Z5603 u32 32) u96 96),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6508,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,(R (R Z7768 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5181 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1758,(R Z5775 u117 117),Z1758,Z1758⟩,⟨(R u62 Z2790 62),Z6767,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩,⟨⟨Z941,(R Z5325 u90 90),Z941,Z941⟩,⟨(R Z1923 u117 117),Z6038,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3022 57),Z6965,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4764 u12 12) u84 84) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,(R Z5498 u127 127),Z1235,Z1235⟩,⟨(R u107 Z2241 107),Z6284,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3451,(R (R Z7529 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨Z387,(R (R Z5076 u84 84) u90 90),Z387,Z387⟩,⟨Z1566,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1566,Z1566⟩,⟨(R Z2610 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3713,(R (R Z7849 u108 108) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z651,(R (R Z5207 u90 90) u127 127),Z651,Z651⟩,⟨Z1797,(R Z5837 u127 127),Z1797,Z1797⟩,⟨(R (R Z2877 u117 117) u127 127),Z6823,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨Z982,(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),Z982,Z982⟩,⟨(R Z1972 u104 104),Z6092,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3120 u108 108),(R Z7049 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨Z185,(R (R (R Z4798 u12 12) u90 90) u127 127),Z185,Z185⟩,⟨Z1341,Z5524,Z1341,Z1341⟩,⟨Z2330,(R Z6386 u108 108),Z2330,Z2330⟩,⟨Z3521,(R Z7632 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z440,(R (R Z5101 u84 84) u127 127),Z440,Z440⟩,⟨(R u1 Z1672 1),(R Z5668 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),Z6628,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3793⟩,⟨⟨(R u1 Z823 1),Z5248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨(R u57 Z2943 57),(R (R Z6874 u104 104) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4232⟩,⟨⟨(R Z1073 u117 117),(R Z5377 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2016 71),Z6136,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),Z7094,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4631,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z5423,Z1127,Z1127⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6194 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3325,(R Z7186 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z289,(R Z4847 u12 12),Z289,Z289⟩,⟨Z1389,(R (R Z5583 u117 117) u127 127),Z1389,Z1389⟩,⟨(R u48 Z2459 48),Z6460,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3593,(R Z7742 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5144 u84 84) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1743,(R Z5731 u127 127),Z1743,Z1743⟩,⟨Z2735,(R Z6692 u108 108),Z2735,Z2735⟩,Z3862⟩,⟨⟨Z897,(R Z5302 u127 127),Z897,Z897⟩,⟨Z1879,(R Z6010 u104 104),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6922 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4718 u117 117) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),Z5449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2226 107),Z6248,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R (R Z7393 u108 108) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R Z5058 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1479,(R (R Z5609 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2573,Z6532,Z2573,Z2573⟩,⟨Z3672,(R (R Z7808 u104 104) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z599,(R (R Z5186 u84 84) u127 127),Z599,Z599⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6796 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3884⟩,⟨⟨Z961,(R Z5334 u90 90),Z961,Z961⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z6992 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4404⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4772 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5508 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2259 48),Z6356,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3456,(R Z7566 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5082 u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1579 u15 15),(R (R Z5645 u32 32) u96 96),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2620,(R Z6584 u104 104),Z2620,Z2620⟩,Z3737⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5218 u117 117),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1814,(R (R Z5859 u117 117) u127 127),Z1814,Z1814⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6840 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,(R Z4152 u84 84)⟩,⟨⟨Z1023,(R Z5358 u90 90),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z6100,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R (R Z4456 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4807 u12 12),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1359,(R Z5538 u117 117),Z1359,Z1359⟩,⟨Z2339,(R Z6396 u116 116),Z2339,Z2339⟩,⟨Z3527,(R Z7671 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z470,(R (R (R Z5117 u32 32) u84 84) u96 96),Z470,Z470⟩,⟨(R u65 Z1695 65),Z5682,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z6638 u108 108),Z2665,Z2665⟩,Z3801⟩,⟨⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z5968,Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z6883 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1080,(R Z5391 u90 90),Z1080,Z1080⟩,⟨(R u71 Z2022 71),Z6146,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4539 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32856 ok32856)
