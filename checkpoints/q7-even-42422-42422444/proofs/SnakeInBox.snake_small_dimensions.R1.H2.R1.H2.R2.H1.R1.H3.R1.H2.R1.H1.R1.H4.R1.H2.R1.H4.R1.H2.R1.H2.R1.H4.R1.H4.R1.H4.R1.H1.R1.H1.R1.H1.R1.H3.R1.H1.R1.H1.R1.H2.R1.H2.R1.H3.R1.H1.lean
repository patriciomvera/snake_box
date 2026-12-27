import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 475188) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 105560230330420) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1130507971483648042) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 7526974222789667537028) (lf 981870486713860124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 1008906380545622070) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 5903624713299868942348) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 116558702747780) (lf 1080949679992946716) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513974) (lf 8855392030659290234956) (lf 16644513974) (lf 16644513974)) (node (lf 53332689952801) (lf 8781623046772594769956) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 10805829787) (lf 7084369473998944649260) (lf 10805829787) (lf 10805829787)) (node (lf 6778560579) (lf 1130488178797658132) (lf 6778560579) (lf 6778560579)) (lf 16175177957) (lf 85771235573788))) (node (node (node (lf 1204363) (lf 13690830906) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1080980466318344244) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 134704671424600) (lf 7583965261) (lf 7583965261)) (lf 1121531563521802424)) (node (node (lf 1695889) (lf 819740897712701468) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 1008918473160097850) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136354476007638) (lf 7453250294686092181516) (lf 136354476007638) (lf 136354476007638)) (lf 3408169)) (node (node (lf 50029725442067) (lf 7113965608) (lf 50029725442067) (lf 50029725442067)) (node (lf 434205) (lf 8486511200076538052698) (lf 434205) (lf 434205)) (node (lf 7181475939) (lf 8781623050071129653290) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 87046201075363972919820304) (lf 864785693569187884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026932878448541828) (lf 138001058545686) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438324303) (lf 100064886702132))) (node (node (node (lf 11074117765) (lf 13691240524) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 126450951569460) (lf 3288703019) (lf 3288703019)) (node (lf 14698602707) (lf 1130525566756962392) (lf 14698602707) (lf 14698602707)) (lf 3227907)) (node (node (lf 3288604689) (lf 8043600157037493141532) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 119855223881786) (lf 3959873587) (lf 3959873587)) (node (lf 14832853149) (lf 7969849205141493235732) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 18143888236557) (lf 131948912001064) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 137998641561608) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 8781623067663315697738) (lf 15369543845) (lf 15369543845)) (lf 3359091)) (node (node (lf 11208532131) (lf 9150620983040286703660) (lf 11208532131) (lf 11208532131)) (node (lf 1477229061658411016) (lf 1130525562596212762) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 202317723713584) (lf 9329164346))) (node (node (node (lf 614411) (lf 125359358771296) (lf 614411) (lf 614411)) (node (lf 1062944631225090188) (lf 7527136373262611120182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 101166210138120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 14161191059) (lf 8043699236229295472668) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 981890278997311552) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364418639) (lf 972878685319921696) (lf 69825364418639) (lf 69825364418639)) (lf 3490125)) (node (node (lf 720662262378037388) (lf 8456585256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115624272048) (lf 1103463281961631756) (lf 106115624272048) (lf 106115624272048)) (lf 16040911015) (lf 3408255)) (node (node (lf 55528894341157) (lf 105557411708980) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 138001058660388) (lf 44535388921925) (lf 44535388921925)) (lf 2023635) (lf 475176)))) (node (node (node (node (lf 286727) (lf 14362001460) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 963882476215304244) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1130522265135022122) (lf 6375989323) (lf 6375989323)) (lf 7986667575)) (node (node (lf 253969) (lf 774704901304713244) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 1080963974583681078) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 10256777044238822162438) (lf 94561892663336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228341787) (lf 981896876067078220) (lf 4228341787) (lf 4228341787)) (node (lf 1585320401457250336) (lf 972878685722574886) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408225)) (node (node (lf 10671579287) (lf 963864884029112364) (lf 10671579287) (lf 10671579287)) (node (lf 6778560517) (lf 1130496974890811412) (lf 6778560517) (lf 6778560517)) (lf 15906676909) (lf 94567328481320))) (node (node (node (lf 1597587) (lf 15033172026) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 117656200593460) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192721) (lf 1130511271360757822) (lf 62128917192721) (lf 62128917192721)) (lf 2007261)) (node (node (lf 1433759) (lf 954848888547082268) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 1008922871206674490) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275530) (lf 909828289194442764) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260715)) (node (node (lf 85231410240267290920763402) (lf 100059450884136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 1008926171754922074) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 972874282441506864) (lf 15369789635) (lf 15369789635)) (lf 3441003)) (node (node (lf 123708011454623) (lf 9150503889449974857772) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503909071) (lf 1130525562327777302) (lf 15503909071) (lf 15503909071)) (lf 110621361578709332299202606) (lf 123154631229492))) (node (node (node (lf 13221798021) (lf 14227947604) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 8456585268) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 882782497342062600) (lf 46734814781461) (lf 46734814781461)) (lf 3350935)) (node (node (lf 11879456909) (lf 8855256896282189807644) (lf 11879456909) (lf 11879456909)) (node (lf 3557187621) (lf 123153758814266) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 909808493958610964) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 2214830101) (lf 105560230330408) (lf 2214830101) (lf 2214830101)) (node (lf 105565935550622) (lf 137999715434504) (lf 105565935550622) (lf 105565935550622)) (lf 13208400242012121219110) (lf 3252619)) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1130496975696117792) (lf 58829979623499) (lf 58829979623499)) (lf 132507124990128) (lf 119855223881735))) (node (node (node (lf 1663115) (lf 131956697071716) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 864791191127326774) (lf 3288719399) (lf 3288719399)) (node (lf 14564384979) (lf 972870983906312200) (lf 14564384979) (lf 14564384979)) (lf 3211535)) (node (node (lf 12013756563) (lf 8855355975473992138780) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 8486511185782886891584) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424395685918) (lf 7010510435711887654948) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391829)) (node (node (lf 990879889489035404) (lf 864785690750517292) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 1130491476795719692) (lf 1597507) (lf 1597507)) (lf 16712081639) (lf 3539327)) (node (node (lf 125905692565637) (lf 123151745237044) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1130525563267301412) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2056371) (lf 1032232)))) (node (node (node (node (lf 286739) (lf 15435874356) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 112157300195380) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972619) (lf 1130507971886301232) (lf 14966972619) (lf 14966972619)) (lf 16577781943)) (node (node (lf 253959) (lf 7527046286976412385308) (lf 253959) (lf 253959)) (node (lf 35737416622121) (lf 981890277923356730) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120901717) (lf 7453151215494289850380) (lf 8120901717) (lf 8120901717)) (lf 3277089)) (node (node (lf 118209782145171) (lf 1116987273641295912) (lf 118209782145171) (lf 118209782145171)) (node (lf 532539) (lf 9150611993433217990732) (lf 532539) (lf 532539)) (node (lf 123709890961569) (lf 972868784883367974) (lf 123709890961569) (lf 123709890961569)) (lf 3514795)) (node (node (lf 14966579351) (lf 1035922479140782124) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1130525562193559572) (lf 125907840311491) (lf 125907840311491)) (lf 69826572574827) (lf 100059182333963))) (node (node (node (lf 872488965) (lf 16107044922) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1117012562409111604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 1130525565012131902) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640414)) (node (node (lf 1187857) (lf 85769020932124) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1117009263874179130) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 7969732111551181389844) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 87421711769747) (lf 105557411708968) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148527) (lf 1080983765792981082) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 107764488208452) (lf 1876069) (lf 1876069)) (lf 3309935)) (node (node (lf 123708011454609) (lf 9150548925446248644652) (lf 123708011454609) (lf 123708011454609)) (node (lf 15436792014) (lf 1130494776270176282) (lf 15436792014) (lf 15436792014)) (lf 131957436235982) (lf 100059450884103))) (node (node (node (lf 319495) (lf 119861129461846) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 954863182198292534) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530389) (lf 882786895388639240) (lf 119311307530389) (lf 119311307530389)) (lf 3383707)) (node (node (lf 1543675923) (lf 1008892084880883740) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 131949851967546) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 6493992588950267789338) (lf 53332690034775) (lf 53332690034775)) (lf 3490121)) (node (node (lf 88521223397517) (lf 1008926169741606952) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 16845832200) (lf 1581121) (lf 1581121)) (lf 15504007335) (lf 3449251)) (node (node (lf 15235113123) (lf 918834384642424884) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1130514567882424352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1666396739890462770) (lf 10469408796))) (node (node (node (lf 81000833945388945089052676) (lf 1032298) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8265096208204882935862) (lf 4228243499) (lf 4228243499)) (node (lf 14564384919) (lf 972874282441244680) (lf 14564384919) (lf 14564384919)) (lf 3326223)) (node (node (lf 46732801122309) (lf 981870487788011548) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 8855473088855513284672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162911) (lf 7969759141945038684196) (lf 123710025162911) (lf 123710025162911)) (lf 3424599)) (node (node (lf 4228128799) (lf 1008900880973856812) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1130500272888872972) (lf 13624713411) (lf 13624713411)) (lf 16644964580) (lf 475143)) (node (node (lf 125355399856260) (lf 136347495383092) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871749) (lf 138001058676774) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056518695862450) (lf 116559775957036)))) (node (node (node (node (lf 1138821) (lf 1032244) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 963886874261880884) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040845519) (lf 1130534360165761072) (lf 16040845519) (lf 16040845519)) (lf 25233924214)) (node (node (lf 81605370723245044590002182) (lf 8486276978811053899804) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446953) (lf 1080969471201902650) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 8781316788803793485836) (lf 136904298930391) (lf 136904298930391)) (lf 3162407)) (node (node (lf 117659959222418) (lf 112155286732840) (lf 117659959222418) (lf 117659959222418)) (node (lf 532533) (lf 9150593983432754987092) (lf 532533) (lf 532533)) (node (lf 123709958062240) (lf 972878685991010346) (lf 123709958062240) (lf 123709958062240)) (lf 3457381)) (node (node (lf 53328528793629) (lf 7527136367765052981292) (lf 53328528793629) (lf 53328528793629)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (lf 62129856897103) (lf 94567328596012))) (node (node (node (lf 1409392645) (lf 123158187999296) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 1117015860944044084) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 1130525565817438282) (lf 14430150867) (lf 14430150867)) (lf 3162371)) (node (node (lf 5435957261) (lf 819740897981153308) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564863632) (lf 1035947767908483130) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9224371956382669815962) (lf 101165002522644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391797)) (node (node (lf 981870491076804746) (lf 123151745237032) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96111964126363120197550110) (lf 1117015860944126048) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848296484) (lf 1071975470918910040) (lf 195719848296484) (lf 195719848296484)) (lf 3441009)) (node (node (lf 1335331) (lf 8855419034664868462636) (lf 1335331) (lf 1335331)) (node (lf 5973254153) (lf 1130507970409906202) (lf 5973254153) (lf 5973254153)) (lf 131407076245678) (lf 105557411708939))) (node (node (node (lf 1138699) (lf 14362329174) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 100062672142390) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 720660604922314760) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681)) (node (node (lf 3422773267) (lf 1080949679992553500) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091763) (lf 9150539929242110165056) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701855) (lf 7969849208440028119066) (lf 69825498701855) (lf 69825498701855)) (lf 3375437)) (node (node (lf 88521223348365) (lf 1117015860944044072) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 16844980232) (lf 106115691389105) (lf 106115691389105)) (lf 2023655) (lf 3219847)) (node (node (lf 55528894275619) (lf 1035927976698888244) (lf 55528894275619) (lf 55528894275619)) (node (lf 927853687049044106) (lf 1130534359092019232) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007251) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 819740897712603164) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 8855419040162426601526) (lf 7449600047) (lf 7449600047)) (node (lf 14967038103) (lf 107757508788232) (lf 14967038103) (lf 14967038103)) (lf 3227927)) (node (node (lf 85771907383428) (lf 1008892085552283676) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 105561572851776) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926440472734) (lf 882806693040783396) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440987)) (node (node (lf 6375596059) (lf 1080958476085526572) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 137998105182220) (lf 1728707) (lf 1728707)) (lf 1630363545429098538) (lf 85764591550475)) (node (node (lf 30239724216359) (lf 963875879145439284) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 1130525563401519142) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523817079) (lf 125355869110316))))) (node (node (node (node (node (lf 155653) (lf 12885426228) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 1116998268757737524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 1130511270018580522) (lf 5436465227) (lf 5436465227)) (lf 8523800631)) (node (node (lf 7527046280383705464964) (lf 1008892084880736284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 1035927976967716918) (lf 11745452199) (lf 11745452199)) (node (lf 5973401685) (lf 6051198665889813790732) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 1237015) (lf 85770363551772) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 9150539935839179931724) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 7969759143044550311974) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 10805829783) (lf 819749698637578284) (lf 10805829783) (lf 10805829783)) (node (lf 5704884293) (lf 1130491477332590612) (lf 5704884293) (lf 5704884293)) (lf 16175177933) (lf 85769020735495))) (node (node (node (lf 1335435) (lf 14227767354) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 1117009263874179124) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192781) (lf 138003206307928) (lf 62128917192781) (lf 62128917192781)) (lf 2056411)) (node (node (lf 1302667) (lf 85765799706652) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 112157300195386) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 7969759128750899150860) (lf 136354476007636) (lf 136354476007636)) (lf 3162411)) (node (node (lf 50031738724379) (lf 131948911951912) (lf 50031738724379) (lf 50031738724379)) (node (lf 368669) (lf 1008926170412744794) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 972878686393663536) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 10625756967207516225552) (lf 9150449846254446313516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026937276495052932) (lf 1130507970141470742) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438291535) (lf 9328607284))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1080990361923141684) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130534362850115672) (lf 14430134467) (lf 14430134467)) (lf 3252619)) (node (node (lf 5436088337) (lf 8264961085922410414108) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 1035951066443415610) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 7453367392674450538516) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 2214830107) (lf 136347495383080) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372703) (lf 137998775795720) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 1071975465952673872) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 11476967587) (lf 1080958476085968940) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130534358689366042) (lf 1663051) (lf 1663051)) (lf 202317723467824) (lf 105561572507659))) (node (node (node (lf 1155211) (lf 15033253984) (lf 1155211) (lf 1155211)) (node (lf 1062946280693858444) (lf 8043645207327418089526) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 882796790993436680) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 135802505339063) (lf 8855419045659984740416) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418591) (lf 7969849211738563002400) (lf 69825364418591) (lf 69825364418591)) (lf 3178833)) (node (node (lf 990879889489084564) (lf 131949851967528) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115624272032) (lf 1130484879725854732) (lf 106115624272032) (lf 106115624272032)) (lf 16577781927) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 112155286782004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1130507971080994852) (lf 44535388921869) (lf 44535388921869)) (lf 2023603) (lf 15301640232)))) (node (node (node (node (lf 548871) (lf 14630469684) (lf 548871) (lf 548871)) (node (lf 100067236438178) (lf 981896874993221684) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731147) (lf 1130525563669954602) (lf 7449731147) (lf 7449731147)) (lf 16712130775)) (node (node (lf 647185) (lf 6715389547731715719196) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 918839882200645690) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 828743704692031500) (lf 8120901719) (lf 8120901719)) (lf 3178785)) (node (node (lf 10256777044239291965446) (lf 981879282806915112) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3959775259) (lf 8855419052257054507084) (lf 3959775259) (lf 3959775259)) (node (lf 1585320401054597152) (lf 7969849215037097885734) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440993)) (node (node (lf 12819095707) (lf 981879282807029804) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1130507970007253012) (lf 55531042086981) (lf 55531042086981)) (lf 15906480301) (lf 3489988615))) (node (node (node (lf 1597603) (lf 15301640250) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035947767908483124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901350691461298487312) (lf 1130514569895690302) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1941725)) (node (node (lf 1695903) (lf 1008892084880834588) (lf 1695903) (lf 1695903)) (node (lf 132504104607917) (lf 1035944469373550650) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275482) (lf 101164465651724) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309867)) (node (node (lf 85232590831888008332066826) (lf 918834384642424872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 8855473103149164445786) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 104465953325118) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 106113677893777) (lf 8265096202707324796972) (lf 106113677893777) (lf 106113677893777)) (node (lf 14362984642) (lf 1130534358420930582) (lf 14362984642) (lf 14362984642)) (lf 110621361574202983892762670) (lf 125353654517812))) (node (node (node (lf 882795696851353733) (lf 131955623329876) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055082509) (lf 131949851967540) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522516036) (lf 909804095508938760) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3449251)) (node (node (lf 11879587985) (lf 864776894657544220) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 125352782102586) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 6272631657866327261206) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 2214830093) (lf 1080969471201902632) (lf 2214830093) (lf 2214830093)) (node (lf 105565935485086) (lf 137999849668616) (lf 105565935485086) (lf 105565935485086)) (lf 1612353544697692198) (lf 3375481)) (node (node (lf 12013854883) (lf 1080958477025542188) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1130500274231050272) (lf 58829979639883) (lf 58829979639883)) (lf 974947) (lf 119856096591962))) (node (node (node (lf 1155085) (lf 15301853284) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 14967054551) (lf 101166881308680) (lf 14967054551) (lf 14967054551)) (lf 3244303)) (node (node (lf 14161240211) (lf 918820094346887196) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1008911876761583680) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658223678075989245982) (lf 747687703466000420) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3473749)) (node (node (lf 1302559) (lf 918828887084269612) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1130493675819008012) (lf 5033730115) (lf 5033730115)) (lf 16712081637) (lf 327691)) (node (node (lf 94569074278532) (lf 125351036928052) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1130534359360454692) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 11543150636)))) (node (node (node (node (lf 548883) (lf 868404) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 1080976068271767604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 1130514568956166192) (lf 16040714443) (lf 16040714443)) (lf 16577650871)) (node (node (lf 385055) (lf 7822194192156302082076) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 1008911876090232890) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967257) (lf 666609716033650700) (lf 8120967257) (lf 8120967257)) (lf 3293473)) (node (node (lf 118209782210711) (lf 94566456066088) (lf 118209782210711) (lf 118209782210711)) (node (lf 483381) (lf 1117004866230616140) (lf 483381) (lf 483381)) (node (lf 123709958095064) (lf 7453277332776530870314) (lf 123709958095064) (lf 123709958095064)) (lf 3375461)) (node (node (lf 14966841503) (lf 94565114003500) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1130534358286712852) (lf 125908377182403) (lf 125908377182403)) (lf 62129856929871) (lf 126453166161960))) (node (node (node (lf 1409359877) (lf 16643981370) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 119855223881780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 1130534361105285182) (lf 5704933443) (lf 5704933443)) (lf 1720444884563640382)) (node (node (lf 1140957193) (lf 1080949679992504348) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880044) (lf 116556688949306) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9224371956933029675210) (lf 7969759133148945661972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244337)) (node (node (lf 120407060603027) (lf 112155286781992) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 1117012562812010586) (lf 69823216705591) (lf 69823216705591)) (node (lf 195719848542276) (lf 111063023091786) (lf 195719848542276) (lf 195719848542276)) (lf 3342703)) (node (node (lf 864779649745649808) (lf 8265123224305089069100) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126458200178882) (lf 1130496975293464602) (lf 126458200178882) (lf 126458200178882)) (lf 131957436235950) (lf 100059450884107))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (node (lf 97318390292621) (lf 981884780365168694) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330785989) (lf 972858889278226440) (lf 121510330785989) (lf 121510330785989)) (lf 3178761)) (node (node (lf 1812111379) (lf 1026906483658801180) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 136347898544186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 7969732114849716273178) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 121506840682651) (lf 119853881704488) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362592305) (lf 138001460477960) (lf 4362592305) (lf 4362592305)) (lf 16577847527) (lf 3473785)) (node (node (lf 8338730055520019054755) (lf 954863182198259764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 137999447359520) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023669) (lf 10469457948))) (node (node (node (lf 81000834017446539126980612) (lf 16644030584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 9150539923744552026166) (lf 7449468971) (lf 7449468971)) (node (lf 14967038163) (lf 118759604551688) (lf 14967038163) (lf 14967038163)) (lf 3227925)) (node (node (lf 10182836931262867980292) (lf 8855419025868775440412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 9150620994035402981440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708973774) (lf 828759099465662500) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3490135)) (node (node (lf 6375612447) (lf 1026915279751774252) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 138001058463756) (lf 14161584323) (lf 14161584323)) (lf 61030076604459) (lf 475147)) (node (node (lf 125355869642884) (lf 8456192052) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 1130507971215212582) (lf 112713566560397) (lf 112713566560397)) (lf 2040053) (lf 117659287601196)))) (node (node (node (node (lf 1204357) (lf 12214288438) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 981901273039798324) (lf 26940786647049) (lf 26940786647049)) (node (lf 6510223439) (lf 138001461477438) (lf 6510223439) (lf 6510223439)) (lf 206716307161176)) (node (node (lf 1187979) (lf 774704904928591900) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 1116998268757737530) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 6051225687487578062860) (lf 136904298930389) (lf 136904298930389)) (lf 3227943)) (node (node (lf 117659959279767) (lf 116553870114856) (lf 117659959279767) (lf 117659959279767)) (node (lf 532525) (lf 9150611997831264501844) (lf 532525) (lf 532525)) (node (lf 123709823844512) (lf 7969903260431649685546) (lf 123709823844512) (lf 123709823844512)) (lf 3506533)) (node (node (lf 53328528777233) (lf 8043645201829859950636) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (lf 69826572574799) (lf 981879282806915079))) (node (node (node (lf 2483134469) (lf 125357211287616) (lf 2483134469) (lf 2483134469)) (node (lf 95668988559498) (lf 123153758814260) (lf 95668988559498) (lf 95668988559498)) (node (lf 14698586323) (lf 1130534361910591562) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 2214731785) (lf 7084369465202851627036) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 119853881704506) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 972878684514615316) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 981871590588432522) (lf 125351036928040) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608856825886) (lf 1117015861346893920) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789637) (lf 972881979022901310) (lf 15369789637) (lf 15369789637)) (lf 3457393)) (node (node (lf 2617548835) (lf 9150566939844758159404) (lf 2617548835) (lf 2617548835)) (node (lf 5973352457) (lf 1130511268944838682) (lf 5973352457) (lf 5973352457)) (lf 1974385) (lf 119856096297018))) (node (node (node (lf 106507) (lf 123159932829786) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 1080963973643714614) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 101166075904008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449)) (node (node (lf 5570256915) (lf 85770363158556) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 954868682575216704) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451415) (lf 8781623041275036631066) (lf 69825364451415) (lf 69825364451415)) (lf 3391821)) (node (node (lf 121506840682645) (lf 126450951569448) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 138003205521416) (lf 106115691389089) (lf 106115691389089)) (lf 16577781927) (lf 3416479)) (node (node (lf 29140078370853) (lf 100062672109620) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982156300426) (lf 1130494776941264932) (lf 981897982156300426) (lf 981897982156300426)) (lf 2007219) (lf 10470015004))) (node (node (node (lf 112710479093893) (lf 85765799608348) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 981884782781349942) (lf 11879702699) (lf 11879702699)) (node (lf 16577650839) (lf 111056043720712) (lf 16577650839) (lf 16577650839)) (lf 3277079)) (node (node (lf 954848892909928580) (lf 8855446047466539712540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 1080969472141819968) (lf 12886417590) (lf 12886417590)) (node (lf 1004422578034032798) (lf 972878685588357156) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473755)) (node (node (lf 4228112407) (lf 1116987273641361452) (lf 4228112407) (lf 4228112407)) (node (lf 1859779) (lf 1130525561656688652) (lf 1859779) (lf 1859779)) (lf 1630363545428901930) (lf 85765396856839)) (node (node (lf 56628540153895) (lf 981890277923356724) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464460) (lf 1130534359494672422) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147495) (lf 136350985551916))))) (node (node (node (node (node (lf 286725) (lf 13690830900) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 105561572507700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1130514568553513002) (lf 6376005711) (lf 6376005711)) (lf 7986798679)) (node (node (lf 7527046286980976582794) (lf 85769020833820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 1080963973644107830) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 6124985642184786214924) (lf 66526426882133) (lf 66526426882133)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 1080949680932519964) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16644571321) (lf 954875279644983372) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315920) (lf 828759099599880230) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342687)) (node (node (lf 12819112095) (lf 864785690750566444) (lf 12819112095) (lf 12819112095)) (node (lf 6778626117) (lf 1130493676355878932) (lf 6778626117) (lf 6778626117)) (lf 16175177901) (lf 94560953106439))) (node (node (node (lf 1597579) (lf 14362001466) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 116556688949300) (lf 58827831877675) (lf 58827831877675)) (node (lf 7584096337) (lf 138003608961118) (lf 7584096337) (lf 7584096337)) (lf 2056429)) (node (node (lf 1433739) (lf 864776894657495068) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 1117004865827602490) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 7969786150348663422988) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 50031738740763) (lf 136347495333928) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 8855446081551400173658) (lf 1564735) (lf 1564735)) (node (lf 7181459491) (lf 882802289357127728) (lf 7181459491) (lf 7181459491)) (lf 3359083)) (node (node (lf 106113677910173) (lf 864785694911365164) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276964839556) (lf 1130514567211335702) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110620845065368920025317422) (lf 112159514787892))) (node (node (node (lf 11074183301) (lf 125358553464916) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 126452293746740) (lf 3020251173) (lf 3020251173)) (node (lf 14430134419) (lf 1130534363252768862) (lf 14430134419) (lf 14430134419)) (lf 3285391)) (node (node (lf 5436219409) (lf 8486322014807327686684) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 123152416636986) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 882786896194338836) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 1946378253) (lf 8456192040) (lf 1946378253) (lf 1946378253)) (node (lf 864796144030826654) (lf 137999044263944) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3424627)) (node (node (lf 12013838499) (lf 1116987273641803820) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 1130493677161185312) (lf 50032947060803) (lf 50032947060803)) (lf 16175194289) (lf 1008926172627337306))) (node (node (node (lf 1269899) (lf 136354475212896) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 8265006136212335362102) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 91264834125832) (lf 52232775720983) (lf 52232775720983)) (lf 3293453)) (node (node (lf 12013723795) (lf 8486421093999130017820) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150566950839874437184) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 6272640672762163413028) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342673)) (node (node (lf 990879889489084556) (lf 819749693805723692) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115624206496) (lf 1130485979237498892) (lf 106115624206496) (lf 106115624206496)) (lf 16175128805) (lf 3473791)) (node (node (lf 88255274414894044026257412) (lf 116553870164020) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 1130514568150859812) (lf 42336231399437) (lf 42336231399437)) (lf 2056419) (lf 868392)))) (node (node (node (node (lf 155659) (lf 15033172020) (lf 155659) (lf 155659)) (node (lf 126455515504802) (lf 1008918473160097844) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 1130534359763107882) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 253963) (lf 774704901707366428) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 954868679756480570) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 7010429357724455305228) (lf 6510288981) (lf 6510288981)) (lf 3211553)) (node (node (lf 84023517546408279781031942) (lf 1035922479140667432) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 981896877409255500) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 882796791798988838) (lf 123710025212065) (lf 123710025212065)) (lf 3473761)) (node (node (lf 14966579355) (lf 1008900880973905964) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128261) (lf 1130514567077117972) (lf 46734412128261) (lf 46734412128261)) (lf 1957999) (lf 3489988619))) (node (node (node (lf 873787397950750852) (lf 15435874362) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884478223274941366282) (lf 119853881704500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 138001460625470) (lf 1728595) (lf 1728595)) (lf 137455329968348)) (node (node (lf 1695919) (lf 1026906483658752028) (lf 1695919) (lf 1695919)) (node (lf 132503030833297) (lf 116555346772026) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 972878683977744396) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326251)) (node (node (lf 85232590957989897477251082) (lf 981884780365135912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 1080983764853407834) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 972881985465417790) (lf 15504007363) (lf 15504007363)) (lf 3260783)) (node (node (lf 123705863938193) (lf 9150539918246993887276) (lf 123705863938193) (lf 123705863938193)) (node (lf 15436726466) (lf 1130491477735243802) (lf 15436726466) (lf 15436726466)) (lf 132507192058063) (lf 9329000500))) (node (node (node (lf 73735) (lf 136353669906516) (lf 73735) (lf 73735)) (node (lf 3288702989) (lf 864791188308705334) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 76971182751752) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3482023)) (node (node (lf 96767761850508) (lf 918820090991296540) (lf 96767761850508) (lf 96767761850508)) (node (lf 1387137825643986964) (lf 131948912394298) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 972878684648833046) (lf 14832738461) (lf 14832738461)) (lf 3424585)) (node (node (lf 1946329101) (lf 105561572507688) (lf 1946329101) (lf 1946329101)) (node (lf 864796144030826654) (lf 138000118136840) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040911075) (lf 3408249)) (node (node (lf 15235080355) (lf 1116987274044571692) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 138001058627616) (lf 58829979607107) (lf 58829979607107)) (lf 974931) (lf 10469310492))) (node (node (node (lf 42334217805837) (lf 15435907174) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 864791192469504054) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 882802288551657480) (lf 122610110881943) (lf 122610110881943)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 8855392004271011168284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 9150593972437638709312) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195735) (lf 7969741127546529169444) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 2214846491) (lf 954857684640104492) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 1130494775330652172) (lf 6644392003) (lf 6644392003)) (lf 136355549855972) (lf 425991)) (node (node (lf 125355869642914) (lf 7114014772) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1130496976098770982) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 11543199788)))) (node (node (node (node (lf 548899) (lf 16107044916) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 1117004865827602484) (lf 26940786663461) (lf 26940786663461)) (node (lf 1827023) (lf 138000521101360) (lf 1827023) (lf 1827023)) (lf 2039929)) (node (node (lf 647199) (lf 8043555121041219354652) (lf 647199) (lf 647199)) (node (lf 62125695672361) (lf 1035933474257109050) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709622509781) (lf 7969660049559096819724) (lf 123709622509781) (lf 123709622509781)) (lf 3195173)) (node (node (lf 100066162565266) (lf 100059182432296) (lf 100066162565266) (lf 100066162565266)) (node (lf 483373) (lf 8855419056655101018196) (lf 483373) (lf 483373)) (node (lf 1013431976714764448) (lf 792726998274670634) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391845)) (node (node (lf 8191210140627843104918) (lf 1080958476085575724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 1130488178931875862) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929839) (lf 9329000488))) (node (node (node (lf 2483101701) (lf 1032250) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 123152416636980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 1130534361507938372) (lf 5704933395) (lf 5704933395)) (lf 1720444884563509310)) (node (node (lf 2214731789) (lf 1116978477548339228) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 981902372551442490) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9224371956933029675162) (lf 7969786154746709934100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260721)) (node (node (lf 711654513434574986) (lf 116553870164008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705583) (lf 9150621011627589025888) (lf 69823216705583) (lf 69823216705583)) (node (lf 195719848542244) (lf 972888582535184458) (lf 195719848542244) (lf 195719848542244)) (lf 3375473)) (node (node (lf 1008894837821505680) (lf 8486484153190006341676) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5973352517) (lf 1130500273828397082) (lf 5973352517) (lf 5973352517)) (lf 1080995317645164718) (lf 100064886734902))) (node (node (node (lf 2751602697) (lf 14362165334) (lf 2751602697) (lf 2751602697)) (node (lf 95119232770189) (lf 1008906378532044854) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237829) (lf 693636807732150280) (lf 121510599237829) (lf 121510599237829)) (lf 3211529)) (node (node (lf 1812127763) (lf 1035913683047759900) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 9150503900445091135552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 7969759136447480545306) (lf 69825498701911) (lf 69825498701911)) (lf 3260747)) (node (node (lf 86322065875085) (lf 1080983764853276712) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592289) (lf 138001863180296) (lf 4362592289) (lf 4362592289)) (lf 1958119) (lf 3506553)) (node (node (lf 1351717) (lf 981884780365135924) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1130522264463933472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056437) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 774704900767809564) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8265123229802647207990) (lf 4228243495) (lf 4228243495)) (node (lf 14430134423) (lf 972881979022753800) (lf 14430134423) (lf 14430134423)) (lf 3162391)) (node (node (lf 117108525670547) (lf 9150566931048665137180) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1080969471202246720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708973726) (lf 7010555471708161441828) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3359067)) (node (node (lf 2080595991) (lf 1035922479140732972) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1130507969470382092) (lf 15235326147) (lf 15235326147)) (lf 58830516477995) (lf 12885426183)) (node (node (lf 1368103) (lf 918839882200645684) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 1130514568285077542) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007269) (lf 119858310889516)))) (node (node (node (node (lf 1335429) (lf 12214845494) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508196) (lf 1008922871206674484) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7583965263) (lf 138002266783818) (lf 7583965263) (lf 7583965263)) (lf 25233924184)) (node (node (lf 1302673) (lf 8855211860285916020764) (lf 1302673) (lf 1302673)) (node (lf 91882494582086001678942224) (lf 105561572507706) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1117015867454570708) (lf 828752500785184780) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260711)) (node (node (lf 1269787) (lf 119852807651368) (lf 1269787) (lf 1269787)) (node (lf 532509) (lf 1080980467258097748) (lf 532509) (lf 532509)) (node (lf 1859683) (lf 972870983906623530) (lf 1859683) (lf 1859683)) (lf 3359079)) (node (node (lf 10625612834976808796176) (lf 8265006130714777223212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1026937276964839618) (lf 1130496975025029142) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438324327) (lf 981879286095626284))) (node (node (node (lf 4630683653) (lf 125358016593996) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 125351439925300) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 138003608223824) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 3288473609) (lf 7527091322972686172188) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1080983764853276730) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 999900282278887444) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 1286173) (lf 126450682773544) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 136347898544234) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789605) (lf 8191327250706466537534) (lf 15369789605) (lf 15369789605)) (lf 3482023)) (node (node (lf 2885984291) (lf 8855446056262632734764) (lf 2885984291) (lf 2885984291)) (node (lf 180325813190724) (lf 1130514567479771162) (lf 180325813190724) (lf 180325813190724)) (lf 62129856716849) (lf 7114014727))) (node (node (node (lf 221195) (lf 14630600794) (lf 221195) (lf 221195)) (node (lf 1062946280693907620) (lf 1116992771199549494) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 855774093314916360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 8265105220901695832128) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 7969759139746015428640) (lf 69825364451407) (lf 69825364451407)) (lf 3440973)) (node (node (lf 121506840682637) (lf 131948912394280) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 138003608223752) (lf 106115691323553) (lf 106115691323553)) (lf 1892519) (lf 3359103)) (node (node (lf 55528357437477) (lf 1080963973643681844) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 1130496975964553252) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056439) (lf 11543085096))) (node (node (node (lf 112711552966797) (lf 918820090991149084) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 8855446061760190873654) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 5534689831825006821388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293463)) (node (node (lf 116558702747794) (lf 1035913683316555804) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 8043735291414593568844) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 7969849213937586257956) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 6375596055) (lf 94566456131628) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 1130534357749841932) (lf 15235375299) (lf 15235375299)) (lf 1630361895557480490) (lf 85765396856843)) (node (node (lf 88858040197222780681601030) (lf 1008911876090232884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 1130500274902138922) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147447) (lf 11543756844))))) (node (node (node (node (node (lf 548869) (lf 14227767348) (lf 548869) (lf 548869)) (node (lf 127005875298467) (lf 954875276826345524) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 138000118448170) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 7527046286980775231620) (lf 1080949679992406044) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 100064014712886) (lf 16040452267) (lf 16040452267)) (node (lf 6510288983) (lf 6272559594774731063308) (lf 6510288983) (lf 6510288983)) (lf 3293467)) (node (node (lf 10256777031044682629126) (lf 94561490010152) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228341803) (lf 8486484170782192386124) (lf 4228341803) (lf 4228341803)) (node (lf 1585320401457315872) (lf 7969786164642314584102) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3375457)) (node (node (lf 14966595743) (lf 918828887084318764) (lf 14966595743) (lf 14966595743)) (node (lf 6778691653) (lf 1130494775867523092) (lf 6778691653) (lf 6778691653)) (lf 15906676941) (lf 94560953106443))) (node (node (node (lf 1335443) (lf 14630469690) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 117654858416180) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965201) (lf 138004682702958) (lf 7583965201) (lf 7583965201)) (lf 2056413)) (node (node (lf 1695883) (lf 918820090991247388) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 112158642372666) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909840411) (lf 882806691430170636) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 50031738707987) (lf 8456142888) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 9150593986731289870426) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 7969876242132420296752) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 123705863954589) (lf 8265060173910305767468) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503909059) (lf 137998776270870) (lf 15503909059) (lf 15503909059)) (lf 110621361578709332567638062) (lf 119856096297012))) (node (node (node (lf 13221666949) (lf 126458065109076) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 136347495776308) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 666609712007053320) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 10805715085) (lf 819740901202378780) (lf 10805715085) (lf 10805715085)) (node (lf 100067571941522) (lf 1117015860944044090) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101304989) (lf 7969876226739257507860) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 18143888187405) (lf 981890277923356712) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550638) (lf 137999446966280) (lf 105565935550638) (lf 105565935550638)) (lf 1612353545167495266) (lf 3506547)) (node (node (lf 15235063971) (lf 94566456573996) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 1130494776672829472) (lf 58829040083011) (lf 58829040083011)) (lf 16175177905) (lf 119856096428122))) (node (node (node (lf 1400971) (lf 15033417824) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 8486367065097252634678) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856315822162) (lf 972868784883023880) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3162383)) (node (node (lf 14161207443) (lf 918820093004709916) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 981890280339488832) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658228184424664121374) (lf 828753601907441700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375445)) (node (node (lf 990878240020267148) (lf 94561892728876) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115221553312) (lf 1130488178260787212) (lf 106115221553312) (lf 106115221553312)) (lf 16711999717) (lf 3506559)) (node (node (lf 125905692565667) (lf 119852807700532) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 137999715794980) (lf 44535388872717) (lf 44535388872717)) (lf 2056403) (lf 16107044904)))) (node (node (node (node (lf 286731) (lf 15301640244) (lf 286731) (lf 286731)) (node (lf 126456052375714) (lf 1035940071326974004) (lf 126456052375714) (lf 126456052375714)) (node (lf 1695947) (lf 138001058758704) (lf 1695947) (lf 1695947)) (lf 16577781975)) (node (node (lf 385035) (lf 7084324429206577840156) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 963875879145439290) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (lf 3244321)) (node (node (lf 100615985488019) (lf 94565113888808) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834533905444192282) (lf 9150593979034708475980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025179297) (lf 7969876236634862157862) (lf 123710025179297) (lf 123710025179297)) (lf 3490145)) (node (node (lf 12819095703) (lf 1026915279751823404) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 137998642053140) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929895) (lf 9328558120))) (node (node (node (lf 1089541) (lf 868410) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1080983764853276724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1130522266477199422) (lf 5839167571) (lf 5839167571)) (lf 69826438225983)) (node (node (lf 927837191354318986) (lf 1035913683047710748) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 132504104607889) (lf 1080980466318344250) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 8781623033578455236620) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 85232590957989897410068490) (lf 100064014286888) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 119855224012890) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 909834889216999492) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 123708011454621) (lf 8043744281021662281772) (lf 123708011454621) (lf 123708011454621)) (node (lf 15436792002) (lf 1130493676758532122) (lf 15436792002) (lf 15436792002)) (lf 132507192058031) (lf 131950724382772))) (node (node (node (lf 188423) (lf 14228111444) (lf 188423) (lf 188423)) (node (lf 3020201997) (lf 918834384642457654) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522401300) (lf 101165002031112) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3514795)) (node (node (lf 1204243) (lf 981870486714007580) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8456585274) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 6272631660065350516762) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 88521223397525) (lf 981896874993221672) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015575691422) (lf 138000520839176) (lf 105015575691422) (lf 105015575691422)) (lf 1892579) (lf 3424633)) (node (node (lf 12013887651) (lf 100059450884148) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1130507970812559392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 811091) (lf 94568469331996))) (node (node (node (lf 80999653353768227677749252) (lf 15436071014) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 918834387998048310) (lf 3154468903) (lf 3154468903)) (node (lf 16577667287) (lf 96762392346632) (lf 16577667287) (lf 16577667287)) (lf 3293455)) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 1035933474525855808) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025162959) (lf 7010528450110397169700) (lf 123710025162959) (lf 123710025162959)) (lf 3359063)) (node (node (lf 2214846487) (lf 981879282806980652) (lf 2214846487) (lf 2214846487)) (node (lf 1614019) (lf 1130496974353940492) (lf 1614019) (lf 1614019)) (lf 16644964582) (lf 1138740)) (node (node (lf 1026915284114751620) (lf 131948912001076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495239061920055308) (lf 1130500274633703462) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 105564659515436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 112158642372660) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958095) (lf 1130525564072607792) (lf 1958095) (lf 1958095)) (lf 206716307161176)) (node (node (lf 647215) (lf 8264916049926136627228) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 105560230330426) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762043093) (lf 8191020978444014092300) (lf 136903762043093) (lf 136903762043093)) (lf 3227941)) (node (node (lf 117658348609682) (lf 3892740136) (lf 117658348609682) (lf 117658348609682)) (node (lf 483357) (lf 8855446078252865290324) (lf 483357) (lf 483357)) (node (lf 123709958095008) (lf 7969786166841337839658) (lf 123709958095008) (lf 123709958095008)) (lf 3424613)) (node (node (lf 1318945) (lf 94566456180780) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 1130491477466808342) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 94567328546860))) (node (node (node (lf 4630585349) (lf 119859653066816) (lf 4630585349) (lf 4630585349)) (node (lf 95669055742090) (lf 1080987063388209204) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107619411) (lf 138002265931850) (lf 6107619411) (lf 6107619411)) (lf 1720444884026638398)) (node (node (lf 3288473613) (lf 85770363109404) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880016) (lf 1008926169741606970) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9224362949183415074970) (lf 855785094202769428) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309873)) (node (node (lf 981871590655615114) (lf 119852807700520) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216672799) (lf 1080987063388291168) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603336999258325028) (lf 999917876880851032) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408241)) (node (node (lf 1008911880453079184) (lf 981879283881033772) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436383241) (lf 138001058578458) (lf 5436383241) (lf 5436383241)) (lf 131957436039342) (lf 864791188308672523))) (node (node (node (lf 9740061023700435124228) (lf 136353804124246) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1035927976698921014) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 720658405899026440) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 5570224147) (lf 85769020981276) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 8265096213702441074752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701903) (lf 972878684917268506) (lf 69825498701903) (lf 69825498701903)) (lf 3342667)) (node (node (lf 121506572230797) (lf 119855223881768) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 138002265882632) (lf 35738356162593) (lf 35738356162593)) (lf 16040911015) (lf 3187075)) (node (node (lf 29139809902627) (lf 1008906378532012084) (lf 29139809902627) (lf 29139809902627)) (node (lf 8043708269824413548682) (lf 1130525562998865952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007267) (lf 131951865233436))) (node (node (node (lf 112711552868493) (lf 85765396955164) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 981884781439172662) (lf 7449468967) (lf 7449468967)) (node (lf 16577716439) (lf 909834881834975240) (lf 16577716439) (lf 16577716439)) (lf 3211543)) (node (node (lf 117108525670533) (lf 981870489130188828) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 1116998268758081600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 7969786163542802956324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391835)) (node (node (lf 4228112411) (lf 94565113954348) (lf 4228112411) (lf 4228112411)) (node (lf 1663171) (lf 1130514566540247052) (lf 1663171) (lf 1663171)) (lf 1630363545429098570) (lf 15033524320)) (node (node (lf 30239321546787) (lf 954868679756480564) (lf 30239321546787) (lf 30239321546787)) (node (lf 990904631520952460) (lf 137999850012710) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007253) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 12885426234) (lf 1597573) (lf 1597573)) (node (lf 1333088032240467976) (lf 116555346772020) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6510223437) (lf 16845832272) (lf 6510223437) (lf 6510223437)) (lf 16711884985)) (node (node (lf 1433745) (lf 774704906270769180) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 981896874993221690) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136354006221012) (lf 7969732107153134878732) (lf 136354006221012) (lf 136354006221012)) (lf 3309863)) (node (node (lf 32437673631771) (lf 123151745187880) (lf 32437673631771) (lf 32437673631771)) (node (lf 434221) (lf 1117009264277127252) (lf 434221) (lf 434221)) (node (lf 6913040483) (lf 8191327239711350259754) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 10625756950164884652048) (lf 8486367059599694495788) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 954875284410613892) (lf 1130500273559961622) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076833871) (lf 94567328989228))) (node (node (node (lf 10000375941) (lf 131955086458956) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1117018059967332404) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 138004682096720) (lf 14295916691) (lf 14295916691)) (lf 3219847)) (node (node (lf 5435957257) (lf 7822239228152575868956) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1117012562409111610) (lf 3959857203) (lf 3959857203)) (node (lf 14832853197) (lf 1071957876316946452) (lf 14832853197) (lf 14832853197)) (lf 3522871)) (node (node (lf 18143888236565) (lf 7114014760) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 137998104625160) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676933) (lf 972885277557784644) (lf 15906676933) (lf 15906676933)) (lf 3506545)) (node (node (lf 2886000675) (lf 9150593961442522431532) (lf 2886000675) (lf 2886000675)) (node (lf 180325813092360) (lf 137999044706330) (lf 180325813092360) (lf 180325813092360)) (lf 202317723713616) (lf 9329000506))) (node (node (node (lf 352267) (lf 14630764634) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 100064014319670) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 972867685371379720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 10403094675) (lf 7822338307344378200092) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 9150548936441364922432) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451359) (lf 855785095008075808) (lf 69825364451359) (lf 69825364451359)) (lf 3457357)) (node (node (lf 121506572181645) (lf 136347495776296) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 138004682096648) (lf 106115288670369) (lf 106115288670369)) (lf 15504007335) (lf 3383707)) (node (node (lf 55528894308389) (lf 100064014286900) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1130500274499485732) (lf 1679437) (lf 1679437)) (lf 2023651) (lf 426024))) (node (node (node (lf 6346382602072256233604) (lf 954848888546983964) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 9150593966940080570422) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 5682263784414951669772) (lf 1777753) (lf 1777753)) (lf 3162395)) (node (node (lf 116558232961156) (lf 8855473069064303984668) (lf 116558232961156) (lf 116558232961156)) (node (lf 136352328261814) (lf 8265096220299510841420) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 7969903257133114802212) (lf 53332690018385) (lf 53332690018385)) (lf 3244383)) (node (node (lf 6375858207) (lf 819749694074175532) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (lf 13355938164155175485482) (lf 85771235524636)) (node (node (lf 88859811084653856798556166) (lf 1035933474257109044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097415308) (lf 138001058709546) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8523800679) (lf 12214255668))))))
set_option maxRecDepth 524288 in
private def p31087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ae3118de980ca04da6dacdb50282018c5be4ddb868e0d3c13f836681e7376c6dc80f318320d641a5809d056136e60c2835b069503ce3398c0d01e608fc5f5824316fa010403182671bb6188c5ec8dc716be378c09e807f013a36a409b82cf05c20b7c5e18bab17f603540df8db89bc701340608dc704ce017c6f18193031e062c6228bab178626c46f3c0d50132379633386690cd618ec31f86430d161a0433c819f025613440834de384ce017c1a7834b05be0d446ef8bfa9bc3062c6d74ddb81e619cc606805f013e0294132828904fe2fec60c823f04862fac5be804100fe04f46ed834706a20d6c5ec8b5f1bbf08640608dc700a2067434586910c76191433386b501320a8420e8c3e9bb719cc60680f304fe306411f8beb04862df41448bfb037e099405482cf05c2376c5d54ddd80a207f434c863b0ca602f46e38db90006015a6edc04103d6009c6d78bc302ea03545af8db980a2086408281fd1b2b19ec397869c8f3b041402b864b8cea08a63ab865281e736546138359183203cc114864b03da2fac10a8bfb0f3a0b7c1a74d9581e61e741a540f39b2a03ca3cec2290c960a2413f8bfb183208540f68bea81e7188c3ce879b01e619cc606809d0326063c0c58185188a2eac5e180d51b7224426eccbd91baf0d6c6134dd58ebe1d026e9c359184d19ce03386729ad701a46b54dcf8c8e1a7a6cac6231b2908a6311890b045236560c9818b188a2f0c31bc4a7122108a648789090f1219cc60682270452192c6ca85210f0a1e1c311890b122603cc1928dcf068e0d2c167828904fe2fec60c81fd0d36190c3358637013202f45af463793620f2c31b85771ba31d84393c75b0e4d373e6138351121e24243c48673181a089c3c2878701e60d6460c8dcd9b7630fa6e5c2e10229372634f80990c8e19ba6e1c6231b8519ce142823681e7371c5ec80f3178605d45d5811f184d07b60f6801d03e5047e170835b068d03ce6e38bd902d60234044864b1b2a188c03281370276053c09e81510036009c0678b9316fa00e4037865f0cc218fc32186b10ce6047c0f78beb03be03ca08fcdc717b205ac0498089023e0d2c1a8835d053630626e3c16b0c4605b40b78bc3175601946e14091812602446e2c1bf03f9047e0b580930122188c05280ad051209fc1428dc517f630646068c45037e13ec27b8463023e0d1c16781fd0d3a191433d8dc7178604ec06780e302122eaa6e3c17506930d245d5411f82d6024c04680890c460d446e3829b17861abc0b6863b17b21a8c0d7822b024a047c44a4dc78c4604dc09d81af01c62f640b78baa9b8b188c0be817917562f0c6e1c0e30275370614d8dbf81321abc6dec7570ccd36ee31180c505361abc31d86670132100c4884db997862f646da89b100ba188c25389b71316089c09586810c7e19a404c8db7818630fa6dac13d027e05045c98b7d1b6700fc03f49b18c461024488cd771875192e4d883250c960a2413f8bfb183227044888d511225192e325834716be1f7461383591832086410d8bfb1b6327345f54da9813a027c1a749cd8382082a4d8c64b068e159c4d8801d041e2d7c5fd8c2706b230644e4c2190fb926c632583471362309c1ac81eb183207043ee89c597f6270610c8b5e93630d1c5f58c2706b230643ee821b16bd192e4d8864b0c3e309a39dc1c104191936326873a93631fec325847f064a1c843fe472586ce0d2a390c5f91b2e18ca325cda90e42192c4e247218bba1754310856705c2310c61f83b5186a19461b78da68c9736a44e68651139215944e085ff0a461c943b1864b0e42151a392c9cd064a18ca328c6231b5226ec4e683250bce17746d885bf0e6a1944392875d0c6e18cc26784db0b9626c42bb847d094e063c0888daf178536c662183bb16bd36be3118dad80ca04ea6d4c3251b5136ae20a84fa9b531ff46a8c5f91aa1369e2f385dd075a0ebc20a847c9b4b0dbc31383ad082a144a6d1c2df184d0d261708c26868f0d2405483469b430a342dc80ab0695367e24984251b0936760e581cd0be1193e32787549b2f365c3ae4d9b8bf6185a6ccc5f90c691ae63ad86b89b2f19443a5861a8c0b1814233460d8c1a17cc17c86209b2b263c18989729b2717e430d41c5838a00b26c8c6030c69363e3af86ba9b1b1414374875b0e111d163a285d08deb1d7c37a4d8b8dea1d7c3a54d89835e146a377c4670dce1d7c37742af855e0a9c0574233850a08ca11ac2830469361e31885bf0eba1d7c39a4d858c2e14146c1c74f0ea21c2a6c0c4831aff10bc2254d7d803600a41cf4d7b88f211cc0764d7986ee0f5a6bbc069081e0ddc1ee4d75853a35ce34c87570d5d35c605080ab03691566397867a8a9f0eb42a785590be1071e053802c838b07140e385f09adf103c1d54d6d80d22d746b5c41107b935a630f84a29acf10640574d65898a0fea6b1c4030855142626985089ac313141ff43d780d2103c1eb4d5f96ae129c5ae4d5d830e06d4286862c89eb0dbc1d644f389ea02ac27945d98bce17646adc4cd0c59356630c85351aaf1d3438ac75b0e293556262862c895b0f242564d5381c203ac0b14d518c3218cc3a58d4f8ebe1d726a6c4930c39352e21e843f005935262c985950131084e0e482830425351e268843709513516243841f07792b76245849315b92b7e56f848715d9) (ReplayFast.packedGroup 6 0x2ea2004c26d0c460a6c6e086af0012013c31d8b9d0d4635dc1168e178ae62e9270ac05d00be2eca700c0c5017a2d625c2c1c1008207aa005c28900c63764079800b06960d3c1a882df05da1c941b380af1bc638045c28bff1742303c5db827302ea0174200804f1b82031460f4e13976a05d45cf4e11976605d45ce4b85981e2e145f04e0980c605646d94b85847e2ffa1a4c7570ce9002e00586250512018c6ec825d01e602740b58193031e062c0c2834900be09cc5c28e0904160b7c6ee4b8597be2e645d78bc517d203042068de700c604f409f807f007e2e12704c0f30512018c6ec800b069209cc02f8185031e064c0b58e0917962e7c60b840d1c1e2d3a6f3c04f1bcd383e0278035017636f602b80991b7a194a704c0f30512018c6ec800b069206140c7819302d608fc33b8e091c1b03040628bd29c1309cc02f8e090d5e18ec3338e0b97423094027840d01313826139829d1be716f460f495b851219de16f820a86930a2410582df17fd002e312828900c6376412e80f30c460074013802b1bc219dc700809d015605ac0c98185010601fc1ee83df027a002c0c783488017009c6f081b90c4a0a246ec825d00be09cc4ad804f001638145da8c171826035420684a70ae60f4c6f9812a9c0f1cbc3424e05843608fc5ab8e0384e6017c311840b0ae626dc11686a50c7e19a404c80c1175a129c5eb400b97be2ebc5e28be917ca0354060800a9c030a241a782df17c23776607821b16a1256e31282891bb2097449e834f05be0bb45d0493d804e378401586230156064c0c783dd173e2e645ca8ba5175208fc2b984a7136d0d261a48b9c8cef189414480631bb20974079867705be081c3cd893d121a2ffa392c09d018e1c9249ec62512b625842cb85c912b9243611289450b3a24f23cdc90f122616744864677804e3784015801d0c4a0a240318dd904ba188c1a38da9069e0d44041807f015605ac0c9818f030a0f7c09e83dd0cee2e7c5ce8b9717522e645ca8ba504da017c060840d094e08fc3cd8dc08cef189412e804f069219dc6e9c27300be304c5f28bd1187208fc060840d1b8119de2b9890f062a24fa1a4cbc917fa2ecc6058c05018209b402e80d500171034253800a81e71894079867700c60d2403b82891ba609746ecc1c90475374e03b8db7184d371e1a8819c9b6f0d6416f834680ef0d245f58bfb00ee085c5af407786922fac5fd81bb00a203cc11e862500ee0224049816b1b8e2f646fa8c1904ba0a141a7834b1b470b3c1a88dfc972735cc14d407786922fac5fd81bb00a219dc031807701e62e4c60c827f04a6303402f826f1b6e368c1a782cf03fa1a6c3a4866b015e100404c4da381e619dc1298c0d04de017c0288193188a26c404c866b0c861a6c6e282cf1b4536de5c98c191bea36dc5ec4da39ba60d1a5c9c34917d62fec0dd867700c603cc11e8625051e0974142823b004e37845e1805d172627040608bd91b72309a5c9c2850cee018c03b8401136202bc0c98c44938309a402880991b8219ac1a88643068e1a6c16781fc869319dc079823d04aa095c6068c1900be099c1a4816b0326063c0c28c4517562f644d8804f0182026433586430d36368c5fd89c11b8237144e2c351059e0d1a1a4c67701e6095c60c8255181a099c02f823d172604f46f58bc3138a0d24144834f06960bb41a88bab009e05d46e64349972604f403b8c2706922f641ad81b2869319dc079825718322d7c12a8c0d17f601444e2826700be08f46e38349068e0d446e6422984521a624e2c67701e6095c60c89c51b470a240e08da30415375e0ba81049727375c167867701e6095c60c8b5f017a01346ee8bd904aa303413380771bb20d2c0d9828902b22fec5c982191b8a00cc34c863b0ca6015a6eccddd1bb1378e0a88dea9baf37745ec8dd7068d37765af867701e609546068de305122fec12b8c1904ce017c1a4834706a2377a1a4c67701e6095c60c821904aa30340df8267059e37741a44dfd853635cc0fe4df78eae1a626f1c1970cee03cc12b8c1904aa30341a583671bc62d7a33bc6770146380233bcb7d01e637ec6fa8bd9016a09fc02d86271bfa30346fb8e010326063c0c58c4517562f0c0b2814101aa013c4d88dc71bca02641378bfb04160b3c08286750cee18ec31f868b0d02067c095812909a6089c4814e0181e637ec13f8e009bef03cc6fd827f1bee38066e9834a9bef2df40798dfb1bea2f640138de1178605046fe8c0d0c4a09840e08bfb04de014401580b51b8e016c31180ab0326063c1ee8c45175630ec4d880d5094e37da6ffc7590d0137f65be80f31bf637d45ec80b51b8e09fc02d823d0c46094411d8beb004e00ac01d8de117860504037865d0c7619fc6fe834b0156064c0c783dd188a2eac61d80d5094e04aa6fec0f31ba637ee312825f04c6019c1428dba80ef03cc312809b013a027c1a582a900ee097c6fcc2631b77070c11d407781e6027404f834b055230641a88da90142026c11e862300ee031c1ed8c3f17b20d9c5af8c3b1b8e0b7c026806117f609a410c8dba9bef04ac04c86d58d0219163ac8668801704ac34086850c7e191433486d50132002c1e74df5830a09fc1ae834a81e703cc6134df38d0a1cbc36a4de581aa013c6f24def818237ba6f8c34b015e0d442008def833a02646f6cdbd0d15)) (q (ReplayFast.packedGroup 6 0x18ee10c80c100a209b404c86670cd618ec32186530d36015c3f487e5000a16740ff490d80a209b404c866b0c861a6c333863b0d5e06fc7158dc513821514167890d068e25841a8859705411f3602c80f30c461f347068b470432394c738cd7717a1394e028826d00c2102c04c86670cd618ec32186af0d36394c5e48e6d80ce0a1411b823b047a06e44e04e5380a209b42b98dc51c5625841678597068e0d4415047cd830a36e41ad809f03661f34203840b1cb630da3e6c6231aee0d6c1a382cf1b720a14028826d0f9a2d5c60280bd0432017c04c8e251b89252e3a4869a8f9b04f41ad8347059e36e414280ad030a1f3413680611296378c7008e5304322d0c5a280d500a2188c04c8e531cce19a410c84630c7e2d1427d86811abe04aa4a5c06100a209b472c80990cd219ac31f86430d4a19e434d8e6d173a252c72f4e6d80c2014413681bf1b8a15cc10c822d04862cfa72fc1051739396605e80b7167d394e70a8051013219ac321869b1b8a2e744a58e591809387e10a821916912216125824317b91f360c782e1023e0d1c1a78351014a02b41428e0d0f3e3854313888517662f2408a80dd1712058c5a6813f04321f324e1c68f11e31d2432b4885910a1e7c311811500520f745a28bbd043215cc3f248858f3e189c3118115005203741ee816311e218ec329868b13862d045c682190ae624fc4a981231109270e3c18b47027e0672478c05104da199c34c809908161f9c10c8e2b0b3e168c4b047e78c4635dc5ab478380a20864729405981e609b40058e6500b21f9c0c782e1023e0d1c1a78351014a02b41428bed022a1e7c5d88bc702da39a43138623005203741ee8b8702c62fd409f85730f0623c404c84a70cce2fe431d84f70d1613f40d047e78016016473280f30c4a188c5cd87e702d605bc0ba8bc7176236e40328daf1bc602b414280291bf62db42e48bf717da0f7412185bd17ea15cc4e1405980b2017402f8bb117da062c70f47e78fce002c5cd8e5f009e03cc734826d0c4a188c04c86670cd619bc31d86430c8e1a2c33c87311cda2fb47388bc7030a36e41ad80ad068e0b3c733846309f62fe46bb8bf50ae617245fb85bd0b4e136c5964e719cbe013c3118105020e0b3c231834706a2068c27e84f317f2134426a8b2f1aee39be2b98bf49cdb019c142823b03862f6c10d8b4a9cd735dc5fa47e78fce03ca734c40717ed1f9e31285c90fcd399e02780991c4e0432732c0bd1695397e06780d51cbd398e06280989cc30dc41ff4e5f9bc22ec272ec0ab069d396e3118d7695df2bbc4a6859715f1396603086231c222ecc04c86690cd618fc32186810cf204ac08684a708c613ec6054e578ce6062c6d780df171237ac09e805104da0d6c6f1834716de0b3c01c806f0cba197c31d863f0d321ac4101829d0b1e165c4e34e5582de05d45d64a85847e2daa541ca87150a165c5414e538066015a728c5e90bba06146dc82f3069d393e3ac865e9c9b36fc14e4e4b859e3712724c6231bb9391e23885129c8b353c3894e439c4630f26eac5d11baa1c4a720c5970b1e2cba71fc04100fd38f63ac86a49c4b389434d4e3b835e0d9a71cc0511c55388e20a8e229c6f2fd45ab8e2b017a35d271ac16d028202640388e338cce1d5c32e4649813219243384e318cd60262717c18f0f3e0d2c1a78351059e0a84357863b0cce1a6404c8203024a2ec2716c1b9047538ae0df81fe9c5317a42ee82f306ce0d1a711c6231c05387e6d782851c3b009c11d4e0b850a08ea607c2cf181e0d1a702cde31795380e23c84fa981f0d6c6074dc38c46102c6bb8c128f3f01946e1467780be090c05b80088017002c6fd867301e619dc3cf8bfe9be719e4082494b819e03546f08bb28f3f03cc00586770512017c4a5879f06ce0d1c1a582cf05da05ac0c9818b1c1537766bb8bbc8f3f252c079800b0cee37ec144818506960d3c176879f16e525764ae82251281374e02b80030209272e70e80988f3f2e84121827300be374c0ba879e937b387c4dcc40716b11e7e02780b704860d44139805f0f3e26e405784011be526e63128623014206c42e48c1f09ee16f461289cb1372134c4de479f80d21e7c2b98c1c9ba70d445db8daf1bd6006c013813d03d62f8405b803b1bba01bc14d865f170b1d64358494b81e6002c60786779bf619cc14486270c460b7c6dc8347069e082c1a880a3015605ac0c9818b005606e40e0816507ba19dc4a58bcb176a2dc45ef8bfd182e304c0a084a7048e22524a5c04f127a252c701823f04862daa4a5c04f17ca38146e9493d8c4e05943118b6f17ba2ecc5e48c051816092c0a084a7112919de0c780a30ce624f45ce400b8512002c0e08677051203cc5c2816b0326063c0c5818506ce0d1c167894a9c33389c04c4dd99c320262578c7490cf1253657d8af50b3a2bc24a5c0631bb2388c6074949929225342c8894a8fcf1f943f385910fd1389e33c8e258e9219aa711ce151c172e845a8804f04da02f45db8e0b1c43035470cc66d0ab204125c2c2890e4a002c0318dd901e60d2c1a780af06a20d9c1768de3170a08f470a8e19181e09b42008ba1009e388405e8df38132199c31d86af1be60a7a710c04f0802387e1368e0116b202642de8e1d8cde0a7c70dc6470d6d38665d08175176d1a8e3518bc102fa2e52351c17502f2) (ReplayFast.packedGroup 6 0x86c5d7430f861e20ba365c627015202740c086cb05611d761ac8346861f0c3c37bc31313b51aee2fc8618861f0c4435d830f0dee306c3ae8bb70ed306146fa8de11bc6009c00d8dfb03d51d766ed818b176d1bde18789210dee0d643ae834f05120a3436081fb0ed23784013801b03e20c042b3886c8ed32ed410c8b448ebb1bdc0c5818f03262f0442e83008def0c3c4908e6517721bdc608835f0eba1da4180475d80ca188c09d875d026d1da6081818d10ba30c23aec627004e006c06f86cb03d51bde03286230c4a0a3c1b281810276378c013801b03d6097c5a9823b04320a0c5f946cb84ae05a2360c05917dd1afe2ae8210861f0c4418786bb86262802255c75b0ded0c3e1898e791cf6291c1878623145a180c31386bf0d961da431a8317099e136c26988b1144e28d40d784990a290c3e16086bb0ebe1c4c3118a2d0c06248431282d505a6040c0fd8a410ace28f43ae8d910ec21d6c36086f7061e0c5418b8221095625dc45882610b9e01f4299838514211d763118a2d0bba179c73b46bb8c4628b430185dd0bce1aec3ae82d50c6a040c73bc4cf09b6134c5138e77146939ee30186270c460c4c51686190e961d7c3ae8d99062e133c26988b1146a06bc28b4e798626292242ec4cf0c4617742f3887110ba134c26d886310aa39de24c847c9ceb360c30d474f8ea21d3a739c66f013139965dc879f1745395e6fa8dfa9cab2e84729c79f176d38be37987110ecd1ba63ad86e8924324fc18989209b7308ec6004a8786a22a1c6dc8ace959b16f45664e11950e2a5a704c0511b8a07f47168bb29b970d645db4a87950e0c9c1998af8950f2a1c1958a689b730cbc52c4db3835e0d926bace5b1855357e615840b18652a160328a849727062c1a74a85847208dc01380a91b5d271e0dc8238937306046f1479f83121e7a485c0650c46242a489c0650c4600c40198b751716242e06f8155027121d60638e088feb1d7c3ae8d98812302443fa44dd976615cc5de4091851e1374005809110e9137604889c709ba21d65f8821916a11e266af8b448f0b108c1e48c3689bb19cc4dc85dd0bd20a341a78091138e0bcc3cf8e1503e60a3c1a5836706a2188c489890912161e243c28a850b7216dc05785450b7602c40d581b11c5e21d427b84dd02462f02542c4010826106426f8dc1018a30f461b84a7177d137e09284df1781271e14689b9069e024433982ed0aae16cc2dc820d0b76100420c80271bc23854351834f05da0d2c1a88ba1009e2ffc60f8267018a272a4dcc28d01220a3c055818f030a16e42b08e2883e7099c1348bec81230a3c0488059051a36e42c683250fea26e44e38a8505be2ec45a5821b17b601140f5802703e52a16048828f00b21fd44dc828d1b72270454186731c2a188c1a3834f06a202ac0c985b90b6e16ec2ab8b9b17da39945fc804f04ce272c4e4c4091cd5271e1468db9138e0b7c2b08210938f189c0b18bc717622e1c09f87ce9383063c170834e93730a3c02c828d031637841a7802700360b7c5a581eb127b086c5ed47fb81be37823fac9090626241a098c3131119047e04e80a31b650246048811f051a36e433986271c1a04c400d8de11c2a24f43c382191c3e2d1c020804502ca2cfc5a081470f9d17560c78dca826319cc0988de11c2a047c1468db91c1a02442c68325127a1e1c10c8e1f168a07ce31385d50c46179c3fe87f50fda354409187fb0f9e187c0b180ff03e6150422c493d93922d323c3c28d04d201440df89c1080216e42db85450b7635d47154131823e0a346dc8e0d012209a40fa80510ce6188c013802100521e1c04e80ab032616e42db83dd0a8a16ec098818b00fe38540f58e1f127a188c485890f1c9a0f2c71b4131804200a431180ab07ba009c13481f500a204c470a81eb1c3e242c4878e4d079626e23c3c0290042009c08f828d1b723834048826903ea0144339862306960d440f58e1f1216243c3c38dc108020f2c2dc85b707ba15142dd89b99c6e3012048c11f051a36e4134867302d60224442834f06960b3c1708351150636bc013801b03d6387c5c980908f372f440b78ba4823f18ec046816b04d201443398623023e26dc4878993138e086470f812509be2d345a281bf1b5e08b4013801b0052033c06f86a703de35b45a087490a822d5c3208b5506d600f400b411f8c7605ac079826903ea01443398623023e22142b989b9150636bc013801b03d6387c3cd4a839caa2e540b68b96937303cc339863b023e22142b9816b0c460b843cf834f015a39240bc816d1c062f5a442c16b179205b40b78bb30f3e2e7208fc63b011a02240798673023e36e405280ad110a38445a682191cad221613481f500a2188c2b9888504321e6e3cd89130a8a25362c88d771c6d22160b5862316862d5c0ba83dd168a00a46d7463b851e18ea3f2c0510cda1a7404c85a304091f36116864581321914352476b862625f2323c885150a2dba31fcd77186d18ee3e680f300b218ec4dc80f300b21f3431d80c100a209b43b58b4d00be026448686690cde18fc32386a50e6209b431287e505260a5472d8b570ae616942a281fb0b92253454182f90add1f960df805f045a15cc3f3476b80ce0a1411b823b047a37ec12a80270372387c6f089c100ba2d1231dc2190ed618ec3f485a10fc9190e3118d771809))) (q (q (ReplayFast.packedGroup 6 0x24b67168bc88f3b01346e987030d3e07f400880050f390cd6047818d02d602a4051804d066a2a0413a8eb9125a374c381869f1b8a07f47168c0a9ba7013432d867d1ba53ae619a8a8104ea023c0c0816b0152013405d80b316d2242c7548b83179203446e28d95020924b619a8a8104ea023c0b580ab01520134496872f0cda1a740fe8203001e151404c85b91cc310344d8492d866a2a04047879f031617a42ee81f505ee24b476e8e61125d389671282029cc3060405580a91db524b619a808f0f3e062c2f485dd03ea0bdc311892c9503023c3cf818b0bd217740fa82f7030206340b580a3009a188c4898bcf186202ec02b86530cae19643ab87490e5e19d43478edd020a042c53d80cf09aa398219ac8130316085c75c833516fe2f8a19ac3350152027475c82b70302085c76f808f0f3e062c2f485dd03ea0bdc409818d02d602ac0268a811d8e1cbc7748eed0ae63b9c7728a3d17d13bb60c0818d1dd63b742e28c449dd717145ec4ee98c4629ec1958a529dcf01340c082171dbe204c05480ab02d60634047879f031617a42ee81f505ee027475c82b715023b1c39780a30c4e188c31285731dca1ee461c4ee5811e1e7c0c585e90bba07d417b81810c4618bc53d8e711dbb1a4433d816b0146013431181050216033c2688e61827204f40cf4a818c4e3b845408e8f1dce302a540c62717d217145f58a8117cd0cd6054809d1d720adc0c082171dbe023c3cf818b0bd217740fa82f7031a01345268a6d1cc20cd476e8ee11dca2fa431785c517d53ae60c082171dbe023c3cf818b0bd217740fa82f7031a05ac05580a9014601341a88e6104ea3b747708ee517ba2fa45428ea904760aac5b581b90b6e016c75c8beb0c5e0cf2772c181031a189c7478c0b1dca3b9e2e28c0d180e2a0628b862f0a022a02772ce8f02d602ac04e80a9056a16dc12b8c0d16de1034317805b1dc7026419e866d0e5e1b12770cbc91d1e2f1276fc0bb017e2f4a76ec275011e204c0c0818d02d602ac054804d1d8e1cbc33d86910d8a0cf41e38bd71db718bc767cea317b10f1e0b580a3009a188c1e34e61811e204c0c0818d031605ac05580a9014601343118bcf17c602ec7478c011d8e1cbc33d8691078f04140ce80cf1d9d023e4098181031a062c0b580ab0152013431183c705a2023c5e78c310432085c0fc80bb18222f8c7478c0100be2dfc1a88e610b6e30cc76cc5731daf35dc6154e618b8a30cc616840d1bdb140404c8ded03452dfe7478c010156027405480a30c4e188c31282b7147a1714619857318561ee61ed8e6107b90f1e409818103161e7c0268b97174602ec13a83c706ca371c10c835713b61ee419987c293b71e7c0c08b9703162e8c1ab818d17523b440b580a901323704333823d0eae2a143578b9d054208942dd89db15390f1e3cf86cb16ca00c40c68ba91da2062c5d1827503022e5c05d816b009a02a476a80990cd21d6431e86670eae1a2c329865d10260274051862300ae07dc0a38139027a06740378351047a0ac20a3c79f03022e5c05580a30c4600a406780df07ba005c5bf8ba5078e051c03846cb8f3e06345d48ed103162e8c13a8181172e02ec0b5804d01523b5404c86670eae1a2c329890b16fe00cc02b821717321b2c51a4ed580be016c5ce8ed39d522d92768c62308123b366bb8ba4811f06040c580a90146013431182d112262f3c05d80570ca619543ab87590cce197c766808f04d209bc6088c01150a3aa411d823d16ea009c0378ecf827a04e2766c18b03022f3c05d818d186205ac02686231aee30ac030840901313b2e2048d749b8f30441688b9e8d9704f40c0879f02d62e645cb8dc70d953b260b5809d015218941308bc51b8e0ac2763c26f037e017c336869d013208142a2859f0b7226c46224ec584fe2e4a761c0d502ea017c18682d102523a3457886829d832a1c54b46ab8e061aaa6ddc5c50b652f7e5ef8bfd00ce36ea75fc2e10eb93af65e7835906093aee0df8eb906720cf4186862f1d4a2f0a75cc6c30d8e1d24381869b0cde081404c8545081a26c414085b89d6b3ad45e14e8f83863a3a75bc3dd17c93ad61868c0c9d670f746094ea182ee01747504eb18386097a2eac0dd0ba93abe1b283049d5b09940648ea917da09c41398bf317f60d64755c5c5056d3aa60318253046d3a9e2008e6917f63a961408ea38b8a16da750c33902521b1c38186869d3f38cc04c4e9d808209540e181ea9d3719a404c46d5861a026436a81289d330d7c18249b9817602cc5e389b916d93a5e06980d117621e7c5cd4e9597fa0c346084e9380ce2842748c13d028228d45b94e8f80ce094411c49c3938606724adc1c112b53a3606a81049d170c341154e89831609fc1a54e878862112a742c05f045504de03286270c4609f4158809d019204dc6d780df02d13a0e03286270c46006c0228041027204ec0c081689d0329241898ace9cff09ec11d4e7d8ac216e273dc04d017605bc0ce810515e21a3a73cc72f0d5139de3558ddb8e0619926c8c0bf177d29065d78a3d8192095c15848d78626235a51ac0630192095c71f46e59bea2ed2324c6490dc9289e189882e94230724141823a902720bc189881293b71e7c055818d0b6e2ea43178baa924309f4105430f905e1bdc417830f066639e2327c64f0dd921b613e89cc90bb) (ReplayFast.packedGroup 6 0x2ebc74782b70b8a2f0c3dc84dc840302ec047816b015602a4026821703761e746e982770e062f0c34f8200878f05ac4dc83350176013402e8e8d0cea19ec3ab872f0ca619b434e83c716e20cb4018821700ad26e605d821904d21e721e3c04d02d63a3433d872f0d3a19d43ab86530cba0cd405d80ab01520f1c4dc879d00ae09dc00280350cc208061008b838a8a16e24dcc0bb013a02a4026821705620adc11e8b83137209dc2e286609707017405480a30372001411d8b6f1483050403749b98cda01740b580990d3a02ac0548623040a15142dc86610b3e1f945978acf0246240a330cc0d1d1e2faa1e3c04d02d63a3433d872f0d521a74336805d017602ac04e80a9037e09bc04c82050a8a0ac42dc823d045a08ac763859f061a064c6194335817605ac04e80a9009a0cd402e8e8d0cea19ec3ab872f0ca619b434e86a9078e086410b832d1d520ac415b8a3d047a2f740df826f0b8a08b404c82050b3e2faa196c16b015602a45ef81bf04de02641028dc30a8a16e460c432986a2065c047862702ca0ca419a805d0c4e065c0478165009a05ac19a8e8d0cea1d5c329867b0e5e1a741e38217043219e43a4868301aa04f4054832d025604a4253866117be305c11081931d2919860548ea9147a2fa45ee81931d862f8a1e3c0bb02d602ac054804d0f3a015c134826f04ee001401a8bdf04023aa42a285b918190cd605d808f02d602a419a879d04d209bc5da8ea917650cd604780a90432085c1e3432d811e05ac0268623065a1cbc33d8e8d1bb90cb60cb80bb0cb20cb419a43c794822ed2196c69d0c4e065c04781650c4635dc01a800501522f941e3821906590f1e05d816b015602a4026879d040209d413b8545185616e403b43358c4e023c0b280a9009a015c10c82171cb62f94196ca3d18250ca6047813d0176040c0b5804d0c462ec402e80d51d1a19ec33c872f0e9219b43418129025639ac02e816b0bd217742538bf903260bdc5f98a8706520f2c04c408f82d602ac05480a30c4617a42ee879f031606340c0808f066a0cb41e382f713722fcc5fc8bc71dde3bcc5f68a85047608f4013802b02720f7409e8bf500c219841ab8ee917de3b74754872f16da198c03746619dde26e40ce8e7b0d223a5c3978b870cc6242c0378b6c878f02ac0548e931dfa198477683c68cc3017c0308642878f3a4c19683350302062c0b5804d0cc230045e480bb1706026433583c70e92000c6f94b839d2602ac05482791cfa30321e3c33503023a4c5e480bb0316300477e832d02d6027405480a3009a188c333866b0eae1d2432e868b0cf204141e380cf06a20d5c09c8bfd027a0ac45c1823d00dd1986764832d066a062c0b5804d0cc2000c489810504e23862330cec9065a0cd40c5816b0152028c02686230cc204e401380cf020a19ec397866d013209c4139820d0ac230ca330c1811d063b6c0c58e831e0604f477e832d066a204c0c0816b009a0264333866b0cda2e0c3ab87490e5e198434586790d8a090c112810b179630440cf84d5067d3c0e138826718213a0e09e8efd031605ac05580a9009a3a0c7648b8301323c0613882731cfa30ca5c1c32d066a06040b5804d0c46199c335866d0eae1d24397868b0cf2041408580d117063b741e3819f09aa3bfe1888ac097072da44858b829d93060476f4e83827a3a4c409818102d6013403580b30cc208f411182470132199c3ab868b1d92070474181ea8cc302cc1968335031605ac055804d00de198432f87490eb219e4334810b0132118c1388273186615841d84efd9d260cb419a8181031a062c0b5809d0152028c026862318622f5c60580bb00be09c477e80990cce19ac3ab87490cba1a2c33c83c7020a0d441ab80cf0006034460b813917220ac409e890b047a01bc5bd4efd831a188c77ccef91df735dc61c4ef9815602a42058e7d18890cb6196818d059e023c5fc8e931816204c05580a90146188c105802b028e0f746228ef78ae630e2196c08f0302062c0b580ab0152028c02686230d9626e45f98bc713923bbc7798bed150a08ec11e80270056070c09c83dd17b604f45fa8061065a1d6432f806f16da3aa45f7835704d63bd610d8dc0865b19a43468099065a0672779c08f102602ac0548e5b17ea15cc5fd8ef18aaa16e2777c03100662db44858b869393188c4e44eed881a39f44d84ee784f23032772c35705413b563118d7717c938b67498bdd1b6302a44e646cb859e1b2a4edc2cf015236c2365c0a90d7d0cd604788130f3e2e6c7498b9d1cb62e942b98147175507d60b5809d015218bc2d4833d0b760d4415b4147815602a473e408f902606040c6818b0f3e05ac05580a90146013431185e90bba07d417b808f066a2e5c5d18ba9017609d476889db1daa1b2c04c8b650cce19a433580310eae1d643a4865d0c7a1a6c540821717323a3c5ce81bf028e081409c8545027a16e40378bab044a18bc52f4a818152028c6e281fd1c5a2e724edc79f03160cd45d1827503022e5c05d808f0bd217740fa82f7102601341b28b9f04320d5c3db89da866b060419a8a811db702ec7068bca95030cd4047879f031617a42ee81f505ee204c0c0818d02d602ac054804d1502086410b8c11182e2f2c5ef8ec70e5e19ec3488edd1dd20f1a540c08f02d62a0413a879c9d7302a40518dc503fa)) (q (ReplayFast.packedGroup 6 0x1340b58eb90d3e1c0c33e8e8c8d6b30c47288bd683f307dc08185e90bba0c9417b81f88caf017413a80a9014601341868123181608ec11b8ea9037208f45bd81fd016600c40378ddb0d3d1916497832b1251166602e827502d60274054804d0432085c60b8be905620adc7478a3d0b8a08f46058b7b188a30f40df830d0166101c322822a88370b4413a818700ba05ac02686231aee2f441e58bd3017e388404c43318e9219e4746432d9782061c5d641f985a2206c195881c83ef0164081808f0152188c2f485dd17622f1c728818705ee2fcc5fc81f703f208063118ee9064e0cbc56041f780b22f1c0c38bf9139202a40818e5117e617a42ee82f7011e2ec402e816b0156028c026862303ee2fec2db85bb04022fb411d8237005608f41ee8bf5094e0a441558bef017a09ac4e542918c46298c57383331521080602c8bc7030e2fe405481031ca22fcc0478bb10c460c3410081f915210806054810300b22f1c7288bf304e202ac0fb8bfb0b6e16ec0c38bf9139206941008bef06be2fc2100c08f176201740b5809d0146013405e89cb047a090c11f8b6d1c7e2f6a0fbc059178e061c5fc80a9020639445f9808f1762188c31781f717da0c3456081f9894e39aa0fbc059178e061c5fc80a9020639445f9862f04f227240478bb100ba05ac05580a3009a188c11d82370056070c11e83dd17b62fd42538ae717e20d7c5f780bd1de90166148833103ee01640fc82cf0eba2fc20fcc291066207dc0c98bf9011e2ec405d816b009a3a3433a87570d16068c2808bf680b30cc414881f7032e040c05580a917de38a4778805883ef064c05d808f02d602ac051804d0c4608041968c2908361a3c34887490e5e190432b86790d3619b435a859900ae08640fc81f7176a305c02e80d50132005c20483691d65166605d816b009a000400181070b3208640fc8c170132102435bce5b1825166623180ab015201342cc8bdf04de38ac31cc545076116660188005000200bc05d816b015602a4026826916e60a8404c81ff027a16ec2cc85b71bbd106e1968193017605ac02681a3033a04f420d86750cf61d5c39786530d5e19b434e86b700ae00bc0008005006218e45b9c16b0156027405480a304d20a6c150809903fe08f42dd859900fe16dc5be46b78326086431ccc170a02305220dc16b0176068c1968193011e0134311841b04322ed460b80d5020e134426a885e883705ac05d819d027a068c614832d0326023c0268b8100ba03545b981070d6e18e43818c170cde09a404c841b18792e065d78bc10c72041c06780d11702011407c4c29865a02ec047816b0152028c026821714f2194c32b87570e9219d434786b3034606745b98bb504d20a6c11e823f046e2eca5b9c13d032605ac06a813f0282041c31c8c1716f62e44134829b047a047a31cc62309a213544ab432d84020b3c0c980bb011e05ac055804d0eba2edc612805d01aa0cb45f08035037629e432987570c7219d400b8107078f0da419ac46307550cb60478bb700ba02ec0b5804d1d1e3a445ff8de504de02642048e5b183908060c980bb011e05ac05580a9009a26e4196881304022ed45d78e8f17663b1c3978691176e06741ac813d06690cb60b589b90176013402e80d51d1a39ec33a867b027a05043ab872f066a194c336869d14f20cb41ac83c694f3013410b803500ad0f1e5b98a3517c10cc6614816b06620f1c4dc82910176065c05480a3009a09d43ce821714f208dc6f980d51d1a39ec33c813d02821d2419a86c306ca0ce41868b6f146a2f726f9c08f0152028c11b809d10262ed45d982b50b8a2f0c2b98e4894f30f1c0b58331017609d43ce82171372040c2f485dd05ee0a440cb808f015602a4313862314f2204c5da8baf1d1e095c0b28335055616dc5e18b879aee137253cc16b017609d43ce8217032e02ac054804d0c46017406a8e8d1cf619ec33c813d0e5e1d2419a866d0d860d941558099067216dc18681230cc229dc2c98a78878f0cc40cb8103011e065414880bb02d602a40268bb117e6035474683c71cf619e45b6813d027e1d245c386c3023e37cc5f682711ba70c3419c4331832e040c04781951ba62ec45f98143066137ce11e804d1d5209545f78bdb04d6086c01a829b00ae198e47886b286630f1c5b6808f17620a4405d816b0152028c026819d06521a44198830d0e5e2fb435a823b046e3aa40e1823d17de2f6c10d829a878f023c5d8805d052202ec0b580a9014601340a0819d06521a44186872f17da198c11b823d006201ba194c0d500ba0f1c094429186a20a4416783470652374e1688c289b7302a405181b9037e36e2614c1971483040c0478195185a0eec520846b185d290605583b718521a0e1b783aa878f188c34186810e921d6433c868d020e067e0cf846309fa13ca194c35105220b3c1a38bf3064e0cbc41a429186a202ec047816b013a02a40268329066a2ec402e8e8d0cea19ec3ab872f0cba194c33683c701320a445ed803500ae086c5f78bf105623ab411e8a4116d90a4605d809d014601341488057005e00c45b68a3500fe2fbc12a81f28523023c5d8805d06a202ec04e80a905222fbc51a82b116da08f43dcc03114810f1e4e48bf903262fcc1ab8ea717dd0cd6047816b0156027405480a30c4e188c312833513720f1c5da88130402) (ReplayFast.packedGroup 6 0x40c5d48ed1173607e40478b9500ba05ac05580a9009a09bc20d8bab0b72151427081ff0d3e1c0c33780990b3302fc5d344e184322dfc5cf441b80b2040c5d4808f172a188c72d8ba505ff129c0fbc57306162aea081c05903222e6c0818219173e2dfc0478b9503262e8c10b8b991d1e2e7418681f900ba09d40c38b97017605ac02681f71756188c11886a50eb235dc3348ba5081602620fbc19100b22e6c0818219173e2dfc5d5821717323a3c5ce86230ae63b32081c05903222e6c0c98ba3030e2e5c2f485dd05ee040c543820103f2023c5ca805d04ea02ec0b5804d03ee1a7c381866f01320f2c72d8ba483ef09d40fe8327065e2512081c05903222e6c0fc808f172a01740c98ba304ea061c5cb80bb0bd2177417b816b015602a40268623020607fc2a282ff0b722e7c5d58d77174a102c04c86670cd21d5c3ac865d0d4a07dc5ce830d0ae608c217fc1f9011e2e5402e8b9701762e8c0b5804d051e0d94708892f1756167c4a741f98152028c0dc81bf04762e72081c04d00b206440c98ba3011e2e545cd8187172e02ec081805d04ea17a42ee82f702d602ac054869f0d321c0c3ab866f0d5e07e46e38365054238442dd8d490b6e2eaa0fcc19100b2061c5cb80bb011e2e5402e8b9b03262e8c13a816b009a1a7c381866f01321a6c3a486c30d4e199405580a903ee2e740df830d067608c42d08ea3175507de0478191172a01740c38b97017602a405182371d5208f43dc8b648207017413a816b015602a4051862315021a7c34d87030e9219bc361809906720c345ce823b00560f745d28403174d01660b580a9009a17a42ee810300b207dc0fc82ff064a09d416882f70b321ad43db84e10166195c0c3841b1d722da434d8ea90e922f243618dd28caf0b441928103011e065432b80d505a209d405580a90146013440d830d0352080c0fe8545037206ec2dc823b17be2f746068b6f0c5e28d40d28a6c835305ac311869f0d361c0c3a4867d0d86043419e84d509b60a440d48a7489c30b442cc86b501aa017413a83250206023c0b5804d1176065432b8687037607f434f869b0e061d24337867d0d86026408684e1067922ee0b582d104ea166435a805d015602a4026818708363ae434f87030cde026476787e58c46102c7384657864a023c0ca8c25182e0d7c148865714991ede02c81f703f20bfc16881030bd2177419282f70b321ad413a804d051e02f43db87e5083622ec622441b85a2166435a8325030e0d94148841b14d122ee02e82751176302c1868928917705ac05580a90146188c11d8237005608f41ee8dc1081630e23f2c04d04ea0b442cc80bd0f6e1ad402e808f02d602a4051881b0fca18bc2068ee28fcb373475a823d046d1ede05580a90b7216dc2a285bb125a080a35ac275011e05ac05580a901460cb470486990d361d5c3a486af0d860cf43178bc30b6e16ec5bf8bb5017a0a822ccc2d104ea023c0b580ab009a086410b8599175a0cb45db8bb5175e0d7c7478d910f6e3aec5d94599842e0864168827502d602ac054804d00ba16645e58edf1dc206fc1868a5f06721b0c36287490e5e1a6c3f2820517062f622ccc21704320b440c386870b3230941af8c168d0f02a440d830d17be19dc1af829114da048c26988bb034e299233bcbff1d1e2f8217fc1f700b2040c04780a916e61ad417f8bcf1772017433b8219042e306c608835f0d0d19de04782ff177201645e781f7020617a42ee82f701522dcc35a81f91256306c33b894696ff02ac0548ea2928f023c4a38bb895df15cc60049478c4635dc61584a7128d253e13b804d017a0264333866b0eae1d24357869b054207fc2dd858f0a8a2bba33bc08f177201746dc816b013a02a4051804d034a0d7c6e380bd04d224bc619840d1b8208f411b8c010cee08fc5ba8e3f17c524be13480ab015216e42db85450b7607fc496cd7305410bfe054810300b22dcc35a81f903ee023c0558e51175a0bfc497892d04d209bc13b8bcb17922f6433982ab0b6d24b60478bad00ba05ac05580a9014601345e68359179602f44a78bd90b7216dc2a285bb05421acc3a4869b03fe38ac496494f97961034736890d17910bfe0478bad01aa01740b5809d0152086410b8bcd17963b843ae8359129d07e602c8103011e02a40fc8b7305fe2ee47288bac96e7061c0c98bce85ff035402e81f906a207dc02c810302d6027405486b505fe086410b86871ca20d1c5e68bcb1dc2253e16782b71dbe09bc775840d1cce11945ea861f1d791a1e0b5809d015201346dc8c1117c60ac415b8e8f147a17145bf823d18022dd4619826f016610343e642ff8152040c02c81f90d6a0d440fb80ab0146189c31185e90bba189449782f712560bfc134826f1b8e300411d8ea900562dd41ee8c2d07f630ac1f184a7129d0bfe60d8db901aa0d44081804d05fe07fc34f87031cb630ac253868685ff02ac2ee85e70a8a0ec423e861f05fd1a1e02e816b0d0e298e18e812a93931d6c3a1c7430ba124ae6dc805d02d60134311892b03fa1a7c381866f1aee30ac2048099017e30b2495c0ab0152028c31386230c4a09a41378c11180208ec754802b16ea0f7461683fb18560f8c495492f83ee016408180a90c4e188c3128e51068e0b3c72d8bd1094e24bc134826f17962f247548b6917a60fec1f1894e925f)))) (q (q (q (ReplayFast.packedGroup 6 0x8c41178011064604a214bc271061a004c00a812f079a08c2004c059028e0a5c04780591d2638540b5804d001616640048b73179e2ee46198c011862060c1968ba3013203543348d750eb2129c340830b025d002614c80591d26002c2cc8297011e243c1968009175a2f241b2830d153a2a5c2b987b6865b102c1984009830e0a5c02c800b1d26166414c890f011e38540b5804d0132199c33687570e5e1abc36280090c5e0cb4605830d06720b3c6d887e517d1002604780591d263854005859902d6013404c866d0e5e1b1414c833d059e0cec33387570ca6060c14b890f001238b401a821b00ad002604780591d2638540b5830d102608946d8885d0011243e04780591d2638540b5804d17b2303475a8187188a26c404c86670cda1d5c39786af0d8a0ce44ed87e5843608fc14d4299809a023c02c829700163a4c2cc835305311ede311862f0d86061c73846c38c463bea198c6230fca10340c38efa85333a4c70a816b16e62f3c5dc8c3103063b2c5d1809901aa19a43ac86811aea129c531429780b23a4c05580a90146188c3128197125a16dc0058365125e0a5c1988357053230cc60086c3005607041ee825d185615cc48746c380b202a431bc55d04190cc64968059015602a42db800b032e0d9449782971d26166404786250c6e251c5e18c0d0f6e09740e080591d26023c75a8bc302d602a4026820b184e0b3c172833917560cc43614947811e01647498e1502d602ac05480a3009a188c4a38dc10436253c1058e2d1c2200ac0e085731d6d253e04780591d2638540b5804d128e0264336872f0d8a0b3c19e89498b22204a31bc08f00b23a4c70a816b009a2ee46198947013218dc6e049478b26166c57c4297815602a42db8297052a251c4a48c32928f0a5414b8931052a0a5c05580a90b6e023c02c8e9312923ad2497c19700b202ac054892d0b6e002c1b28e93011e188c497894715f62b8c54c8af5044a30345d98c010c5e049c09183331816064473d8b9c928f3a4c1ab829312ba3002497c0591d2602ac054892d0b6e002c2cc819706ca023c0b5804d125e38544e58afb15322bd42d08eb5186524be1ab8c33125e102c6ba492f86ae023c5dc80591d2638540b5804d1c9a026431bc21b0cd62f8c31b87491b622e8c33c82cf1d1924b631289290b9124ae6188191174524a60a380589177199c04c47b786ae0c344c2463797c6306c1728db08b333c0c1358c0085ff188c2048ddc80b302ac0548ef100b1040e1868ab680b301640c781030233046413b827917e504665fd82751865040e2cc80590306063c081808f02d602a4051804d02322fec5e18bd9186631144d8805d0132199c3ab865305fe303411d81c314f22faa17fc08f178601740b5804d1362026433487590d4a1a0404e8623061a06fc115823d1b6a18dc09641198b3201640c78103011e188c08c8bf918622f0417f8c0b061a1edc3e1c40b1df51ede17f8c0b037e023c5e0805d02d6013431180990cd21d643528231083715cc77d42ff811e2f0402e816b015602a4051804d0c4608ec01581b903860f745f48c39042e102c3db41198b3201640c1818f0c4604641b282ff0f86106c45d8bc717e62fd45f7862f125122ee054892b1176086410b8bde9257063c0c183650152028c31181b9037636e411d8bdf0c5e2f24602892986ae129c57348bb881a05ac026805d013219b439787010cd61d2434d86670eae1abc0c7818306ca13840fe82cf125618bc45d892917a2129c100492b8a8a10340b580ab0152028c6158c011822129c11d8237005608f41d9829d08c6165c27548bb8c5e24a41ab88bb040124a602e840d0c462b9c4a788bb894e304a3e1c059031e060c1b2840d011e05ac05480a317622ee45d68bb5176618bc10c835704761f0c0dc894e85ff01640c7818302320d94206808f02d6017c17f8bb117722eb45da81bf04320d5c4a74119881a166404786230232204c5d88b87011e05ac05580a90146013411d8ea91d1e00ac0dc8b67175e016c3dcc2170f6f195c2704119881a166402c8183031e05ac05480a3009a017404c866b0cda1d24397869b0e020bfc20d87b7178e2f3c5e88bc91dc218bc253823b042e13ac0138eb908c60b3c08c47b7881a16640b5804d00ba026417f841b0cda1cbc38086670eae194c32e80590306063c04780a901461edc494862f1176129c60282371d5208f43dc8b769253017405480a3180208dc754823d0f722dd245dc59900b2060c0b584e70a02301c04780a90c4e188c7548e8f02ca23dc0a08a7916d51ede313862317e62fd45f6862f094e3aa40b28b6d028223da35ac3091581106e05580a90146188c1e183dd005608ec32142ff881a16640b5804d00ba0264336872f0d8a01640c1818f0c4635dc0b5862308361a1c17f8c2a8d0f18bc18683550675106e311841b179d19962b98aba8b3301640c18ede88372f441868573094e2aea02cc10300b2023c0b580a9014601345ca8b9b175201740fc8ed108362e7411d802b03862e6410b8599175609dc33284e1017a02cc7698b9e8ccb02ac32bc5450759166602c808f172a040c5d480a30156188c054841b173a08ec01583dd174a129c5cd81c31732085c76881f900ba05ac02686270b7215142cc84e104ea2e8c7288b97174e145c280895089c337240ff441b80b2) (ReplayFast.packedGroup 6 0x16620b85b88013023c00480bf177e016405580a90c4601b40c281871cb60ca473e808b079a30c461c8c45061a19921e6c08b0652396c03681850c460f3455d8ac10ce218bc4a74671815202ac02c8009017e39f461f43cd80da061400480bf01160c34616408b81560164045855d0761022e05480ab00b2002473e8e93181a01b40c28c01030e302c3178183173a0354194808b02d6013423184eb0dfe1d2433c81068653002405f8e5b186e01b42538009017e061c61e406d9dbe002602c80ab0152188c0048d771cfa1f92004c08f00b23a4c70a816b015602a4026806d0012060c0c28187033e276c04c86690eb21a0435286d31cfa0ca40958671128d0ca63118d77079a047c194885c823f2eac08f8c32879b2e74194c0d5062e04ba08fc0d5061a04ba004c06d011e01647498e1502d602ac054804d0c4600240c98191033e24a41e68d77023e19c434087590cd202641e38d5f061a2b0455d83290b422f62338c12b025a03541868ba2823f02a405580590326067c0478e931c2a05ac026892d023e02621e6c9290012064c0368623079a19c46bb8d5f061a2b0455d85a1136119c61e68929015202ac02c80090326067c0c8806d011e3a4c70a816b013a013431180990cd21d6434086a50da619c46bb885d01aa04bc1868a4090bb2e8c5d2829707a90f3649480a9015601640048193033e0644749892d10b9002602c8e93079a24a405480ab033e03cc13980091b6e2ffa1e6c92900b200244ed806d011e3a4c70a816b009a02641e68db7031e03cc04780591d2638540b5804d013219a43ac86d300da188c51a8d7711ee004c06a83d5174923de51a86231aee023c02c8e931c2a05ac02680990cd61d2433c86690eb21b4c0368ba111ee118c53183d51839298e0558369075528d602c8e9317fd0f3633487590da61a943408e1502d6188c1e6812d0256004c51a830d186635dc1ea8c2a946b19b4397870118022f246058c0d0c5e139c2808c06879b05ac04e80a30c4604f41e68671146a2f3c6bb813f028230ac5c58b750ae600fc1e983df010128d6311830d15822aec6bb89c58c5e3bda338cbd9186636d4186823d025e004411543cd8c4630046058c0d045f18bc42f41238ce20262036c08f00b23a4c70a816b015602a4026862300da060c0c2818712ba067c4a889db061a0264334866d0eb21cbc34086a50d8a24a46bb8123024e08bc06a8128845f0c340ca8c390c5e0c7419d4195861a15cc191822e824f2ea42538ba482473114253891080db01640b580ab0152188c0ca8193032201b40cf8127065a35dc73e8d5f061a0f1c1948122878f2eac2058ba486530134194432d9d2639f4496419f9e023a4c6008e7d0661049e03681950322023c02c8e931c2a05ac05580a9009a188c04c86690eb21a043528d771cfa047c0938129002203541188e171755049e0ca806d023e19ac3a486790cce1d5c3458193099e05ac3118127061a067c5e7411f8cd61d2433c86670eae1a2c0c980591d2630041e68bc880db06540c8806d1252047c091c32d17b1047e02c8e93125a025c0908123027a00240478e1502d602ac026813f028226c42058e5b174a2e345bb8a35023e2f9411e8035037a08ac35387490c8219e400b83c711ed26c6488892f880630fa496c64308163032036c19503260164749892900da24ae198892a80db06540c88929024604f404780591d2638540b5809d0146013431180990cd21d6434086a50da621746bb814317b22dcc5e882970ae60f4411783df00da08f40428b6890bb023c02c8e931c2a05ac02680990cd61d2433c80a9173a3a3420dc2cf0d7d065604780591d2638540b5804d12a2276c20d8195125203cc13980990cce19ac3ab87490d1619e442e892d175224bc5eb492d90ba01647498951011e106c0ca892901e609cc4ed8e1502d6188c2538d7717a2379c5d2485d811e01647498e1513b605ac02689510836065449480f304e6026433487590d4a188c09e8123138a048c09e808f00b23a4c70a800913b605ac02689510836065449480f304e6026433487590d4a188c2538d7717a204fc0a08b8d16ee28d4496811e883701644ed8e9312a2023c70a816b009a188c0c7895d061a09c404c89b10cd21d6434086a5125204a4008822b046208f442e841b1889217604780591d2638540b5804d013219b439786c50012027405484a7122218bc42e833a93b702ac05486231cfa398477c49b1827a01647498951031e2574138830d011e38540b5804d0c46026433487590d4a24a44d88c45138b2f5c6bb813f028230e45c88b7b0ae6047c11e822e9363257418684a7122218bc41a49118c4624424aec623186235dc2538c2a92a3190c2538c0a929f15cc615494781aa2e72495cc0104e630ca0cfc92b033e23da497c19d138a3a32496c23d011e01647498e15045608bc0de8beb0ae63b52487c457094523de026810690bb0d4415847e580b23a4c04787b7902613745e143d58ae60f521e6c08f00b23a4c5d9816b009a06445ce8e8d06520c9c0ce43398c4618bc25388f6866309c4773430b859e082a0a3cdb71849002602c8009061630440a3800a86170164004830b1b86051c60c430b80b23a4c0048bfd04e2023c5da830d1c2a05ac05580a9009a188c04c86690eb21a043528d77182639f460c82998ae6)) (q (ReplayFast.packedGroup 6 0x188c0048b8309f61b8c23583bb185d2f6e08e816d15062f3c5eac2ed069d2f467498c06972337d46164b8d8c462e1e03483dc970710540454b8186960d6460f4b7184da09dc5f746e38116002437180b1017a02cc05f8c1516d20c345bc8063082a2dac72d8b7096ef0b445b9c57314b12dc620a8325099e17a42ee8c371c862a645fb82f705a23a9452c8573187d2dae13e80ae96d32de40908c0685331a04352829895f3101c57ac94712211b8e3118d770dc52576034862307ba0dc41ed862504fa02bc0648d608dc72574186817701160174004804d0c461b8c20084fb08c62bd47118ba501aa041c33d872f0d522be457dc9471876101c61b4af9974a100413883250bd217745fa82f7037e0b441188a5f0f3a168410c8c3b1d4a304a57ac95d0dc60c341e5882e94c70d5c54b46e392ba09c40bb808b00ba00240268623013219a433587590e921a0435286790dc60a64711841514c62e92371c95d04e201740bb804d013219ac3a4867901160024311841509f6118c540894714ca1b8c0478e2317492a063118009082a13ec231804d15022b8e06a810695a309f475146e38c46022c004841509ee13f427d846312ba09c402e8177009a026433587490cf219a43ac86a50cce1d5c371830d099e29940df82310792023c54085550b6216ec6b18a999c862e9a540ce231755023e0bb805d011d28d6191822a85330c34138817700ba0a624edc419187d257672d895d13b6101c2058c3693b7257413c817701160174004804d0c46026433587490cf2276c7498e23082a298c5ce49db92ba022c4a789db011605dc13c805d009a026433587490cf228d4532c009009a188c71184151736298e27d80d508c6041a51ac06704f2013404c866b0e9219e433387570d5e0c940048623146a02b427d84631c4611ac520821914c608e411e83530535298e33587490d36013401581b903fe15146d34a41809a371c0858b9e946b019c00486270c46189411b823b0386098c20a84fb09ee02bc23580c70a35276e033808b001209ec4d8c6270c46105427d84f7015e11ac065851a929f09e402e81770012188c5f68e23082a253c5ce495d811624b461d892f181a019c5088bfb064a04640bb805d0012188c71184151756253e27d80d505a2118c73346618cd61d2434d8c0d00ce28445fd832502320024026866104f6085c0dd823b03fa009c16782d1022a2eaa496c419125a251e1458e7c925b002420c8177028e0f14711819517da2ff45ce86718432137e168879c878b09ac13a8bee832b0a1c778414788323a92047c0d505a2399a045ce5b011e022c05f8c3c824309ec754408b8116023c6228c39081604846188195181615cc1e28bf9028e002a1e2c08b011e31140ca8c0b00ba04741948c170432258448684df127d0ca6004827f0ce20d2a0cac05d001201340338a11050a19cc5fc823b069e0d2c11e82770372070c167835117d2085c0fe869f0d321c0c3ab866f0d5e026414d816d182e37d45eb41218116023c622840b00ba01340bb8279013219a43ac86810d4a04847498c0b0ae60c340ca8231002204a2090c08b011e3114205805d02ee013413c80990cd21d643528bf90242302c2b9830d037e08c2090c08f17f2022c622840b00ba05dc02682790132048460b8219065216f461e432984f2026433387570d5e0d4c150412180ce19a43ac863d0cce1d5c32e808f00ba013413d8ea9046e08ec5bd823d037200c4194806f078a048400b49299b6e307a47bc0bb017a02fc6168c151bea2f4a3e0c6c117e11ee61b880c907fd023e3118d77011d0cee0798c32865300c4039408f8116129c61d8e6102f20174004804d186e02fc0478265013219b439786c5067630141948c2b051209fc5fa8c130d0f08644864329813e129c61b8c3b0c4a0c34317832904fa1ee2194c4a7065230ea19dcc3718761894142827b18561724609862f0b7a0c24568408f894e30dc05f808b187639840bc805d00120134047833f180a09cc04c86690cd619b43ac87490e5e1a9433c869b0d8a0cec3438c2b069e0b3c1768e8d024d1a1e61b8c3b0c4a0c3431787c1015e1a1c06587b98b92304c2de8ad08d0f30dc313851717a21404564433b84e600245fa833b18560d3c1a582cf0d0d0cee5fa81bf04e605e402e830d0c5e08ac18d833a867f01340338a1104762fd401581b9038609dc3dc8be4811f129c61b80bf011630ec730817900ba002402680a1011e301413980990cd619b43a4872f0d361b1419f895d069e0d2c167868717ea0b7c60e4687809a371410c8c1d06b2304a19fc4a7187609cc0bc830d0c5e0cfc16786bf06530c340bc82730c5e0cfc167833b06a2129c3138bf50d0e0b445e881270236391c0db408f814e022c2538c3b1cc205e402e8009009a284411d8bf5004e06e40e1827717ca026410b866b0e921a6c0fe82cf022a0d3c09382d11855022e3118d77011e30e402e804d187a02fc201808b015a0994140828b051a0a1c60b8bf91862302c10c81bf02ee0ca23f2c5b10b76090472646ff84320a846b98dc48ce30d6461243cd817a02cc5b8408f81160a2c1408265015a129c0bc805d0c46023c6bb804d186e304c5fa80bf080a06fc10c83298132138433385450eae16c435785bb04820a72047c08b050e129c321408b882e3bc2036c23f0121) (ReplayFast.packedGroup 6 0x134311819f013219ac3a486790206251c3e5833b186235dc4d8833918551f2e13e8e930116002431181f709f619943e3c30d0f7626c2332c463009a11e45718b9c83ef188c6058c451aee0c343328c388207017402686b5002609f40cf80991d26022c31187c7020607da3e3c6b515a2004a081c6b5002609f4749808b023a00243118103019602bc3dd87cb0c5e3ad2081c66d0e5e1c0426780131d26022c31181030c5e2b04273830d0a022f2235ac01304fa3a4c00486b5064a37d41a78db717b60b3c176841701e61f1602e804d17fe09cc04c866b0e9219e47468ba08f87188c5608ab709aa2ad235ac6b5082a0c9a35ac0131d26105c04586230d6a07de600833b1aee07dc61546b580263a4c20b892b00ba013404c808b0c4624341e386b5061a2aec560859d0aba2ae235ac41518150f1e31186b486530c3413880990cd21d6434086a5025a04bc0088a34864f05dc0bc8c30802700242f485dd002609fc1a5834f06b20bcc193840106523a947308e428653100460e8660864f1f0c1e3801304fe00241a58df50116189c3118c1d0a2e0c9c5e38bf90a022ca459187c5055e16dc592859101e50c9e6fa832704fe0c941948ea306750f1e1e387c38026002413f8b80878f029c009827f001237d41e389b1064d0f1e009841701e6029c13f800906960d645f8827f001226c4194c677001209fc1a58351078e0ca233bc00904fe0d2c1ac8df517990f1e02e804d04ee37b219fce2501310c9e0bc816d17ad004e009832718590ce6311806715de1f1a193c0130116002431185e90bba0c9c20083391d4a35dc71182f7078e30fc73482d114f6168453b43398c460ce473087c318890ce62008ea4864f05dc02e804d064e10547528119013219ac3a4867914ca0c9c009841500123a9408c862309f6118c267808f15310c9e00983271d4a022c3118d77187e0ce41868abb138a2b0219cc6231aee05dc02e8c3d0672190c13d833e8673022c00486230c5e1f2c19c80af04f6301a19cc11d0c4e03240658b6917a605940a08338864f05dc009808b00ba013431184170232026433387570ca630f45fb8c3f0c5e2b041868c071d1e29e45f340138cee0c9c009805d00120134311841509f63a94231811917d10c9e19386778802101c2018ea512210c9e0bb801301160174004804d0c4e188c19384fb09ee118c7528119013219a433587590e921a0435286d30cf22a045328d771c4611ac047885d0a36253c06583d580ce09ec057436980d20f6a193c4150027022c02e804d0c460c9c33083d5186205e46bb8c2b1d4a046419d80990cd219ac3ac87490da619e45bd836900260eec1d58c2f08c611c40838ba28cc3188c20284031df50f560bb832701160174004804d0c463a9408c80990cda1cbc38083d517f22fec3178ac10f96139c186850117da2f1c13d80cb015d0f563118d7700ba05dc02680990cd21d64369808b077623dc330830d15820f540bb805d011619a43ac8681061a04bc0678009023e310c23881168cc319b439787010cd21d6436981770116017433b866091ef01740bb804d013219ac3a4869b0cd21d64340808b0c460da40098015075a04bc2a282050666217a1eac3d511ed2f76033823717070ab4057432781160174026862308020c9c61881791aee105c61581190676026433487590d021b4c5bd8013025e0c5c0954b7b87aa0f3c60083e302422dd2193c40101160174026862302ee105c08c80990cd219b43ac872f0da61c046bb890d064e19dc18683d5158223de3178c388cef189c31186250cee18bc273841f079e2c34321812107f519de61c8c0b079e04841f18b7a864f01340458417080201740bb81190132243400486690eb21a04336872f0e02188c5c183bb0cde1c0c398866b0e921a6c313836900260054097830d11ee118c1d7854503fe081410b82cf06660c9c33b82910b520d7c2128517165123de0bb8401015a029c04784eb1752302c620823b08e223da486c6690eb21a94340817700ba2444330829712192e0e3118bf917f61ad631786b4921b19a43ac86d30d0205dc20080a1014e022c02e89110cc20f3c18683df07c20f8c0968c3516fa04f4021808089d718bc27541038c4e145c0458623188a2f643308501020523de01381168dc715146dd408b8dc623dc5c1890d011630241448e7d0015022e5ee8623011600245c184f709f61b8c5c88627181d24365ee808b099e306c60f8c2500ba00243118bf7182a2a6410c8d7702ea30dc205890d1cda301a612cc1f011600245c18c1c983f306c2c686e30c46307c6bb8d5e98372e0c371833b17c230263718c2d17bb2e0c3718bdd128e0cec2038c09001630441368c1a98132e0c0458623001213ec27b8bdd0c4e09f46048df5181f11ac28d4c098dc62e0c5ee89470676101c0cf8c1a97bb188c0458009170613dc27d84630dc6189c3128bdd0676101c60f8c1d0b922dc4711846b0a3639441428c0f0b7a30240ba8125173608644a04c09880e017402680990cd61d2433c8a65077608644868c08981f017408e8e13173e03546078e66983f046460d4c1d8c4613dc27d86270bd2177413f8df506960d3c28d835908da0bca60dc08b0c4600245c184fb08c61b8c02e804d17d3388c5d180d502ea2f9604c8e27020d2f765c18bdd17c30a347784bdd8116))) (q (q (ReplayFast.packedGroup 6 0x254045805d0c4630544a38bf704321e1c49b822512a5047e08f8c14825b04b40cf429186ae2a42096c12d01b2100403b808b0012188c2f485dd185a251c1868bf71aee30dc2048a991c860b4417b8a5283ef0804148412d825a067e06c80770c4630fc205863e825b03640818c010c8610244968c0a820710040ca40d98026022c08180d9025a03cc0058329033e0a5c0268623126e255c4a9859d044a15cc4a6419f81b2040c03b811f980e0a1408f412d80ee04b40cf8bf6825b040c096826700120364146834f059e0d2c1a8807700ba013410c8dc50d3e1a6438187570cde1abc04c82a102f216ec19c85b6825b0364146810300ee047e004834f059e0d2c1a8804d180e019c508867304762fdc11e81b9043209a46fe40d980ee30b406c811f00ee004c045830d0c462b0455d86250b921f1c61f40d981b23a4c03b8c06823f01dc0fb805d009a040c00980d91d26166404c86690eb21a943408bd1185a01dc045805d0c460c343dd812f025a0044069813d045608f4121823f171e2de45f38947008a028403f40d980ee07dc081805d009a036408c80990cce19a433587570eb21d2435786810d360cb4616808b0232188c1868abb1cb6047c7378bfa823f01dc0fb805d01160c3409780cf0c462b04004804d0432371471582cf078e045408f432d80ee30b403b8bf700ee07dc02e804d01b2046408180130116086419643c78c4616742cb8abb06560a82196c6230c4a301c2e48c3f078e1514720832c878f019c04c86670eae1abc19f84e1059e06e41008239047a0a6a0fbc177185903660fb810300ee022c3118bf701b230b20fbc10300ee2fdc6038c2d04ea019c143823b046e05dc0dc823d1251040e03b8013182901de04580090c4617a42ee80770802101c201866112222be45f08d771c4630ac5fa892d05ee2e9406dc30d05a2294a06cc219020501de009808b0c46189406c85c901b6002c03b81f70b7a255414bc2190f8107de00980d901b6002c03b83290c4a172402e811d001201345f781f7013205e47098e23182d07de004804d0cd219ac3ac87490da61a6c0fb8bfd00ce0a1411d834f17be06e4167821703f907de3118d771826022c02e857307a6108459640db8026189406c85c901160174004804d0c461d0c1e380db1d2624ac42e8177013219ac3a48679052e16f43e58abd03ee0c3433284fa852f036406d8e9312560174026808b002618942e4874310ba05dc04c86690eb21b4c3528681023a188c14b40db878e002431180db01b204643a180130c4a1724045805d009a243419d8bf310ba16f447b821900ce151472684e1047a271a486c0d90232017402680990cd61d2433c86670eae1abc3a180130c4a17240458623121a16f43e58b31157a0cac150821914ca2fe2486c0d902320f1c5fd83bb076e310c61a836f0756118c238808f17550f1e3a180130c4a03642e4808b121a3a4c495885d02ee0f1a42ec623067630042de8d7710b90f1e02e804d013219a43ac86d30d4a1a0474980130c4a03642e4808b023a188c20a81f7078e0a5a486c415064e188c04580d9002618942e487431aee046405680a700ba0134486833b17e630ac2de8219165a39342b9823d046e3002486c08b01b2004c31285c9082a02b4053890d047608dc0dc823d12522fec3e58bf89253017402680990cd61d2434d808b043237040fe82cf0401243602e804d013219a43ac86d30d4a1a04009862501b21724045811d0c4607dc3e582979222303475a8297157a10841e747cb8c4616f43178b308e87004c31280d90b92022c02e804d0c46304460c87cb02ee09e40338a1101322fbc33587490cf224344a78c170c5e1d0c494494f8012188c27d847908c62902494c17700ba013413c80990cde1c0c398866d0e5e1c04045862f09ce10942d4490d8026019c5088bef044209e40bb808b00ba013431180ad082a08ec5ef8c170372085c31784e10e872cbc2c78b3081b303642bac41717c1036606c819f882e251a06cc0090c46105c06c80db82ee05d40cf40d98aea105c045805d009a188c06c8bf31aee065410c82691856300404c86690aaa1d642dc85b10d021b4c052809f0b76393411e8243047e2dd45f18041010601fc1ef813d07a6089409640d98aea1634045805d009a188c13580990cd21d643408743061a2aec560812f01b603642aa8ab90a4617fc2a389c90e3d1d0e20b81950aaa0edc1d6836f180515d62c68013011601740268623182205dc6bb8417032a304c4a38bfd1d2a0f1455d8ac10aaa02642ba8ab90cd217fc3ac85470d021c7c097875b01b603643a148f78b7a0cb242ecc2b0ae62cb23e5c6231d2a306455d8ac10f8f164455e432d8c462cc4596859d16550ca608c8b7100ed07ce0f9826f17dd040e1868936802700240098e9304fa040c2008329065a39f473087c70676102c3e547c79cc2022c00486230f8e07da3e5c623187a30dc4ae84f686531004203840315e9040e009827d0012040c194817717222f6a3e2c623061a18bc56046b5882e30fa194c103002624a41944339883230f2194c10300263a4c045804d00ba30b41948c068207004c13e80090c461ad4081817702ea2f6c6fa819f864e380c5d141038206004c004827d069e0bb41678db7064a1ad474987c5128e0cea081c6b5002609f4045805d0012) (ReplayFast.packedGroup 6 0x372c5da419580e20024311819500ca04ec0138e0b061603640388813009a0f6c07984dd081639a42cf85930b42190c10c8945044a38da1edc30b08022f84038430b832a01c4185828507b6017c0308c0487b7204c06c8071032a0c2c142828d09ba03cc02680990cce1d5c32983db0ae61a1c5fa430b8c460194004813b019e009c6f5813d0f3e01c4026834b069e394411d8351059e1d0c02f80990cce19ac3ab87490d1619e40ce8105172d065606c8013176a2ef45d8819508062efa0cac21900262ef403080710012013404c8e6d0cd618fc5d98749051a1a6c725834e81b301c400980090bd2177413f834b069e0d6472982f280e3188c0ca8ed7002606547328bb90c460194004813b019e009c06c83cd102601840388bf31d263004084857306760a2c185833102fa30c41e3c419128d0cc602682ff01310c2e200894685ff013433587490cf20c2c082407180c2004c0ca8e651772188c03280090276037c5c58deb027a03641e6891318221e0c32a87590cbe0bfc0b78bcf185a378c5ba83e300e10bfe06c81951822004c7328bb90c460194004813b01be2e2c1e687830ca61d5c33a866704d20184067804d0132041c200840908c613ec61841958c4635dc0ca42038826251a0cac813032a080c749863f0f3e19940ca82031d2618fc3118065001204ec0678029004e03641e6879f0662013417f8ba5180a017c1e3809908022bea1e3c04d0cd61d2433c8107020a118c16783c685ff06541018e930c7e188c03280090276033c01480d9079a1e7c198804d00c20bfc14e809885ff204c74982ff07a50f1e10580ad07550bfe33587490cf2013408384630aba0eba101c19501b200243138625023216643cf820302f605c45cf8bab174a2e5c6f185c9174e0fec5b285bd07c620fa101c0d9032a04642cc83cd0f3e080c1ee86b68407065408c80d90b3201943cf83cd0c46002409d8027019e0bfc2f485dd05ee19bc101829d881624ba101ca85047a01843118065001204ec0678deb027a0f343cf804d0132199c33587570e92197432986790cee0f1c1018eef00de2db402b82551279080e030804d013219ac3a4869b0cce1d5c357865d047a204c10c829d1b82163c10084e104060f2400281bb05a201cc5cc825516c90f1e0268b9f078e2fba337c62300ca002409d80cf00521e7c3c386c28b33004c0048bc30c7e2ed45de8bb100c2102c2cc817b0116388c5ca4599817a013404c86670eae194c3578219017a019c0098599004e08e411e829d0b7a2efa2ccc0670026013453c8057175e00bc01b81c3005a0dbc5dd43d387a62eaa26ecc1317fa15cc60c42ff815a08ec3374195882e251c06c8417032a01940048623027600a42aa83ac832b0f1400980090c462ed45de8bb1017a08640ca84fb08f22e540bd84de832b004c0ca8bb300c22ed410c80bd009a022c5e082ff0aaa1f921eecbf50ce22e921e6c009017602f470283cc87b7188c03280090276037c5fe8b890f062fb219cc55704190426781859917f903664098623052e042419d8ed90212036413d8c0082130a5c00486270c46189426e81091d2609f4096863f00d20f6c1ee87b916d504263118d77052e046426e88130012013431185e90bba1ad4032879f027604b417b8029019e09ec19c84fb08c61b0c3dd857317ea2e940df82d10cf604223ddc79f180a2e740bd87868d8701345d58c0d17f605ec16881bf0cee19ee33d872f0d3a195c102433984f6188c03280090276033c3cf80131026013404583390f0e190c3618bf5174a06fc31782d114be0414112867b13061cbc152869d1512163c10247878c460194004813b019e1e7c409804d00c2102c2b98bed173a0b44082867b0e5e19b404c80bb01662f246f18b6e8673004c045862300ca002409d80cf0f3e01346068c450cee017c730867b0e5e19b419c80988d6b004c4098009009a2f0c5d88bbd0c7e018420580671d1e048413d8bdd13622ebc5b3808b178206ec10b80b30c5e138434cc58f12c50ce605d80b3067104b63138623025918fe00987b689bb204c31184dd0d323a4c35a8c070ae618fa3a1cb9d1cf62f2234cc01309ba1a6404580ad014e0a5c004862302322efc3cf813b004e033c11d8d77033e19ba34cc0ad014e004c40980090c46276c2088bbf186e04ec2b980270476301a26ec0ad014e0a5c00980090c46105404586991d260cc426e86ff8276009c31b4699802610540458297023202fc05680a70012188c26e879f0276009c067823b1aee19be2008813009a19bc02f80990cd61d2433c86770ae62fd41e38ba48cef01345d583c717f519be20080ad014e013408f8bed173a018416880991c4e397a26ec0bf080202b40538013102601343118bc31aee13745de8e8f024208dc0308baf16ce08f404c803507c638cc039466582f62eac5d283d38ae62e721e3c2d102090ce65ec8de316f90cb613a8bec825b01946f5813b01be04b40574297882e3a920cfc013001202ec05980bf17a62de46f18bbe825b0324065816881b3004c00486231772300403280d8823f004c0048623177a301406cce1d0275022e0bd817f17521e7c5e04013802602f405f8c150116004c05d86768117004c05f80b3017a30546168b69061a022c31188268027004c0cf4077809a1bfa009c01300ee0364096811f0802)) (q (ReplayFast.packedGroup 6 0x1cbc36282ed0ae62fb4168832c85db05dc5fd8c0d05a2374a115c4dd1d2a3b02100c07102060bb460c822b182d023e0048b5700e2040c100829705da023c1e6c009168d0cb61848a4c811f0f140048b4b064e05dc02e80c100a2102c1ab80090c460cb427d8463011e388c5a1432d80ce00240568237047a26f2193c00916bd0bb60388365020600243118b5f168e1e245ae83570c5e2b9a117c0670c4a37e411b422b8c46129c117420180e20d940818113035300245af8b4d168e15cc1868a62822717a42ee84dd1d2a30645678a970c5e2a1c60b8e2305ed040e11580710226019c143823b0386040c0dc83c50bd2177405581830b720bdc2a28297030e060c0048b4b0f122d7470f8b4300a208040ff80d505a206a2115c62500e2044c0338287046e08ec0e182630206031c20b80ae820701c40898067050e08dc11d81c3047a0f140bb805d0012040c5a7800916962d1c7068e1f00a20d5c6e04113822608ac0c1818701b7036c03b422b822601c42f485dd06ca08ac0c882f700ee0c340048b4b169e2d1c5a1835705a22932089c00902262d5a14bc009169d0a463368098845701c41b282238012188c5a68b4f168e1e241868290822701c4089419f8806398a08cc3c9130d044e1e2817700ba00245a58b59169a2d3c02880c508060c340df80990cd219b43ac872f0d021a94362822b047a090c11f8b3f1692018c020811310ea031c5a0807f01a604f40944113861a05dc00486270c462d1c1118357083213dc27d8dd30a360b442368b4280e304ec0048b5300122d5c14b811900e2189c2f485dd02260bdc1768187033e3a3c090816500ba00243118b4b16862d7c5a38b49167e0144168840b0076050405a88c71c6a0f24460419f8bd2177408982f7052e067a17fc0511d850bb62f485dd02260bdc14b81958012188c5a58b4316be1e245ae82d103290a5e5bf8070828f022404c411380e2060c0c881131d1e048402e800916962cfc5ae8b59168e02245a4805104ea10241f18146822701c40c881830226089c31385170c46301c5e489511816140453a8b2906662ada113c30d0447189c28b80090c461e245ae8b59168e140455b42038c46296452983c9149d044e03881910c4e060c28b811300121e245ae8b4d061a1f0a0f9c30d16e5067e0048b4d061a067a0a3c03b1c6901c6038813b80122d12038c071025b00245a9407180ba04ec038806704f608dc11e81211d1e05dc0048b5700122d7c2058b4b00a204b209dc071082e09ec5ee85b6825b00245a58b5916922cfc13a803b07c602e4039ce9f00e501c6038812d0f6e05dc0ba83271c462e8a096c12d1772051c045412d828e0c9a038c009025a04ec3db807716a617a42ee82f700e2188c18681f317ea2e9461d8051037e03541688a5f14b218bc2ce8c39040a105427d869f08c61c0c33e810c83e70c342f485dd05ee067e0048b4b16862ddc5af41958c5e29ea09dc009168a04b403b814701b717a42ee82f70012188c5a58b4316a61e2406d412d80ee0a5c3db811f8012188c5a98b5716be0c342b98abb1c461e2206cc00916ad02260048b4701862d6203bc009169901c6038827104de2fca038c32d1801004e1408eaa80130024038811f00260a241a5834f06a20b3c176808901b237d45418077082204b206cc08900260654038408980e2004c0048289069e0b7c1a58e93011203641b38de31bf604ec04887690c8d04ee009807101b2002c004808900ca0a246f5834b069e0b7c1b381ab015e1064176811f173e05f460b40d9811201c4009800905120d3c17682cf06960d447498df5025a067c03b841901e50226038801300120a241a782ed1d26047c35183c70c7d004e3118d7700e20024311801300ca04ec0138e0b0c46004c03280090276006c013879f01b201c4409808901e613740cf8de31bf602440f58646833f047c40988850ae61e6a044c07100121e7c146834b069e39441a882cf00ee10645f040778c460194004813b019e37ac09e879f023e01dc73d817d17ad01de5cb81731751004e06c811f0112024c0388013001201345d88bb5043201dc0338673050a08ec11e834b069e06e46d140778026047c044809300e2002431f8bb3051a0d2c1a78351059e01dc2dd84170b6d0656101800a823f396c0cf8071032a0024144834f05da3a4c08f81f3001615d403841f38c4607cc03280090276033c6f5813d00e21fec1a782cf06960d4440986271bea04b43a1816904e6089c11180f3104e1fb420c807d0556145c41088310f0a20a20f9c07100120d2c00988130c7e2ecc133822704462ed420b85b7055e0aac3cc411f80e206540048289069e0b7c1a5804d0c4607cc0328deb0276033c17f8367035602bc20083cd0132017c030811e879b01c40048289069e0b3c026866b0e9219e4082807100120a241a782df0026395217fc62300ca002409d80cf004e37ac09e807105120d3c17682cf06960d44749804d1bea04b43a180a10802017c6f8809905fe2e5a0f9c071032a0024144834f05be004c5db419580e217a42ee819503e61e7c1e6830b9d123b141ac82f283e702f405d807100261b945d6419580e2002431185e90bba0654132834b069e0d44167830b00ca1e7c6f5813b1ca20bcc09e8027019e0d6411d81f30e850c2e038800904ca0d2c0098bb104d2) (ReplayFast.packedGroup 6 0x117a117c5f30c4104d603281348273019409c422b8c4612e2038c3c300e1089e0338e7e811705dc045422380121f9a101c3771add08060048b5c83f300245ad41f780122d620d1c00916a9067e0048b4a832b00245a4414180122d0a09bc009168104a60048b3e824f270c02b41218306045208ec58b04b9046613580c106ae0a6a081c05f02ee0c34081812882272e143524109830e13ea081c2311cf21a1206dc7030d8d01c601c85e90bba01c43cf830a80e300e4038875d03e5030e26a89ae81331b2436b407183e60b3c01c8df504fe01841ac8ebf06962a0c0c9807101860b3c04c803904fe0d641a58193013a37d475f8a83023201840048b4b16ba2d34204826f037e0ac411e822d02061a9204cc071007209fc1ac834b032637d475f8a8300c20264061ce8f024219cc11e8009168a2d1c3c48b49167e035401d8141016a01bc095865d0eae19fa04cc03904fe0d641a58df51d7e2a0c051800916962d34137857301b62d7a038c03904fe0d641a58193015637d475f8a830232188c5cd8b95172e07e45d48127081202640388ae106222aea04cc0391d7e09fc1ac834b03262e540938df5172e189c311812102ca2d940a088dd0622233a038c061173a0f4c13785b9174e15140618dc9040900e60f9811300e2002404c8b5716a601840c08deb029e04f46f1879f00122d3c5a18e59167e2d04135804f02f600e4084806f0cbe1d64334819f16b10426004823d04862a145a6409980122d4c0048b5702260474749810906ca01c4030879f00122d3c7068b43168e013c0bd8357026e2d040688195031a2d7420480990cce19ac3ab87490d1619e40d18105020e0b3c26881f6832b00243cf8b43009e01843118deb027a067434786910e921cbc33c866d020e02642318401081213ec5ae413780122d345a7862512162cfc12f8243060e261208ec0710f3e17a42ee82f702260d9417d4113822609f403880650c4604740c086fe823b04b4038811d026e0c3c0898e9300122d5c5a681470ae62d7a09bc11300e200245ab814716be00247498b4d0ae6102c138879f1686013c5a3817100c209f45ac8089013219a43ac86a50da6065409b823d045a00540de83d116920f8c51e8b3e832b19b439786c504e200245a38171059e01941a8833d0c5e2d740c689b0822701c4089879f0bd2177417b800916a606046f1811d061e1e7c0ca81f380122d420cac35f03ee0024313862516962d5c5a182d107920fec0ca4113825a01c43cf85e90bba0bdc089419583e6298208fc1df1ab1046602780511735044e08e830f0f3e0194004862316962d5c5a38b4300a209d4030817105a2036c5af840b0ae62d345428e8f024209ec11d823d16922cfc01380b5007601cc6d783c9031a29ec3178b5c81b70184028800905022d640448403013219ac3a4869b01b608140dc81bf04762d3206dc2810dc501c609d812d02260c340ca80db00e23a4c00486230c4a2d3c08f8119040624dc5488293131609740e08200840700241e38788823301c4100801d0231047e0048b4f16ae18945af85c9023d04667498119018e018c0048b4f0c461894145820103822d2412e823f00fe262c0d28d670f1108061458338823300245a78b570c4e188c312825f167e090c4c9898b07f604620cac0db00e20804089830d04fa3a4c0048b5716be06542b981870f7e26c2100c14700e106a60c180ae828f09f42ab8dba822701c4749807681b704b40048b5700e2036c1b28e9300122d3c11183c70351036e09680d901b601c47498e1502ee3a4c495800916be2d342058573061a1ef414c81038eb219a40a340db80e209f406d84191d45036e0048b5300e23a4c0048227169901c609d80710259023e14385b880e300245ab8009169601740bb8071078a040c04780db0c4a1724193840b02260a5c10080090bd217745ac85bd04060bdc5a182d114b60cac5444203830e388a0f9c203065629ba089c0710206023c06d818703e6044c31285c9023e0c9a0f9c3c502ee01741a88327081607cc14b820180ce00245a58e0116b2014404c85bd137a199c11e875704721abc0e18e1f054107ce19386250b920a5c08fc009169a2d6418685731599036e0048b57023e023c081807100120c9c14b80db16ba102c1e281770bd21774253862f03ee0bdc0c1805d001207cc06381b3036e04f40ac84fd1682139c069870502561b2434441f38c461f241178e59013e02640db866d09fa1cbc38084e6832b00245a687890f8a2d7208fc00916ae01c4081800901b62d2c193829706a2014408f80090f122d74317862312ae3a7470f411f88160a5c1e2817700ba08bc05480090f122d7472c862f013219b439786c50e020cf427582cf08c6046c0ca40db823e023c0c180da823f040c2f485dd023e0bdc0ca411f8206047c03b408f81b2023c05480a300e20d9408185e90bba08040c882f703e608dc117825504562f1c5e58b97178a0b4410a8645065908ae11e85e90bba0bdc0fb83c502ee01741158357018238441e582ed07b62e6c02789cb0b220c2454e43db9c2201444e58dc10b22085453682d117310bb65fd8beb00a208546e0422b8bd2177417b8bef1b8e0d5419641f38bd2177417b8365078a08ac1768bc717922f645cb82d103e50bb60fb817700ba0d5c0608e1107960f4c02780990cda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c2f8490d870e242e290853291ef131c28b48dd870a14ca15cc4d30572173c2e685771ba218c215cc4d3057212a2467c48d070e1bfa45dc62b02ca058c01f8082910b147c29983e90b321c6a387c5910a421c3c2bb44a989a612a243ac58f0f47148c2bb47998b1601f412f4739804a0eb2321c6430e711e5e3cb87a30f31217621085be8feb12641174797862a1e5a3f3cd4f0c65116e22d87af8b3e112a3d6c5810c591eae26683fa82a30544180479786261e5a3d4c06300ce097c12d8589107d19e603180650cf11e8e18f87a28f4f130c24a86f28f4b0ccc6a847a180d2018c1fd478f83ba1dfe29085348cf3131c0d7816482a31fd4052806900c6006403380230be6082c3bf867906be0d6c0d780390f421f9c3d1878f02a207ac3cb885d03ba1eac3d682250f5218b426684c10f4a1e9c1e48ca10496344a3d4c7a900ce161c2c087a50f5e108c14a8d1490bb019c43a415186b60d7c033885d02a11f9e034867906b600e41af85f30fce132c316831f10ba0c4c3cc485d8032008c42e858903e121d64428875061a33a462e821919e921d66778ccb05a233923f3c06300420064033806501fe059c315825f06260c7c3cc47b5879212a23d0c7a10f6915ee112857a8f0301a403284bd10e91dfe3f3877f0f011f9e18b87e68cf3018c010801900ca19e40b0488580c6019c0328c9b199e090c668487588760f1242ec06300ce019412d826106be18ac0b2454d8a9a17c241fc019004607c23bfc3130efd1e8618987a08feb00840518114845f182c11747e786421e8a3f2c28303920832325c64b02091f2e13e873a8f93010c04141d1839e07442f8450f80be099c73944f98a1e13e23e3c0d50eb11f161e88b87097e1c923e1c061081218f23e0c4ff09d11efe0c581348f7b061405743f1898a0fc431643b1882e0ec23ddc7f50e951ee66ab86188a6f148429b47b787c60f8464747878f0e0c0a3cdc5c10f1319343a947878c1606140db849905f608ba3c2c0c719251ab625a86ac8f07011407f476984fe0ac23afc5730b4d1d6e0338285015d034606880d518fd1d660278be48eaf012401647518a5a1d2630885f08227099c14d81131d091d1e18785870b12021a3a2c5bd05411c4620a83b08df7103c38845d182de386408545cb83160a141a242b98ba21d9c37d85430b2215dc2e586308567032404142598572027c159415184ba097c0ae815104b204ec03b830d02591d0e13f834e8e8327cc18f89968e7b27a418f898c8e67147c29a47318c421d9a397c4c30c591cae26182988e4b11041e3410181be04d207ec101003603f2391c5910c651c762ee862c8e3310ec14c471789361c02388c37707591c3e29983a58c861ca21cec39d003e0e92382c5e50c591c0e02183f306e20e7a380c4bd08760f2a37fc6e90e2a14cc2e7844a8dfb17d431646f388720f2a378c395061d1bb62c8857a8dcb06bc1b146e38e121412370c28506951b7e3a6861a8db703dc14946d78a5614a401646d588760cb20d6c2a51705069e0d681a7015d1b4e15583648da3139c37d46cd8556172202dc06100b61b32367c06100be1b22366c42307d51b26290857c8d8f0a145c9468b803607aa037c19d0d1601ba362c04301011b0e1b48b8706e23582360c5f503e106260c480e302690ff62c583fc8d6f028404f85b68d6b062408a46a589921a8e2fb862c8d3f132c31642e985ba0ba434dc37b06f217c234bc05f04e21b5234ac373073d1a4621c8298845306ec53c822903f91a3e1ac83448d0b09bc0df805f00a238c44a5868486eb064c1ba468b9c9e1a321bac28d1acd02ce01880b306e91a262f9862c8d0f0dbc1d9468583fa0b3c1a2425984b218b2340c4c90c5904fe20b84f4824f0a341a6403382da04fc019812687470dbc1d1437580de39dc116437386ea0dcc2f8467f80ae192c1e9467b8c42141233cc0ff0996059233bc4310706112a17ac61f0add0bbe17785e305e907d620681f480e7016c03944e180a2138219fc051067d19d605a8e348ce305bc707410384e2040a337c05f1d1519b61358ee48cd72b7456f466982de26e2333c0090f11199602281ea8017002c360465f813e1c9232ec6231ad9015e026805683fb01440fe422d80be08b2095c05d025504be02e812e80df016c037420580a208120ffc05103fd0436027810c820f013c083410b809e042a082c04f02090f3e03083ce8463017c11846558ea21d12323c7510de119163a886cc8c871d4438b46418eb61b6a00bc749002d18fe3a486968c7b1d5c45d46218e221c3a2e8c7110df9168638886f28b3f1c4437645998e221b822bac7110da1150e39e872a89d71cf439144e78e7a1b7a26ec73d0d9d12e639e871888b31d7c22c44b78ebe1c7225ac6c90e6512ce364870488db1c0c39844618e5e1c0222fc72f0d210f763ac83dc88bb1d6434a445b8e8e174222cc7410ba1005e320801687bb18f400b41278176013409343db809a05b405e8219006604fc09343d9850a08ea1e9c0d5009e375a11ac067046908ce0338232810f018c043408380c6020a1e8c06907b108ee033823a846f019c11b423980ce08e21e5c5f708b50f1e31184b4878b188c25b432d8c4612ca040c063010101fe031807e810b018c042430f8bea150a185c5f708c10bb62fb845c853317dc22c42938bee) (ReplayFast.packedGroup 6 0x1d262fa85270e91266e269899a9347268c5dd407b899a161c03d8b5c97d70a545e64a7f891a29fa5f4c2bd0bfa0b4a56bc49315ad29162fd8a4497cf2c9c2188b1897cb287451c848d144528762498491143929c62488a7097732194246884c8c9333346848c731a4633843248d2c951300ac00f8529151129261e48bb8945b29242698a2c97c72f7440b4be1890e2022334c4210cd12f7e250829897bb2034244880897b7164455a4bd98916214a280cce31a76140469e4bd7836e05925eac0ad01420ad2255c3c909551eb62fa87ac97a70e541b883d097a3164450842b987920ae2255c4d10956351a5e7c6691b2510b62168298979b1e6c35d4bcb8872125c14c4bc98b2e16fa5e3c41707552e9626d86308df30dc41eb46478c8e1be2458c3191749226e44d88b0974f160c34448b1974e22c25ddcbbb14052f16308852f0be10e5e264807b072e0ffa5e1c41f0a092f066ab8616968f2d1c5d44baf8c1e17c24d7c0c1135d0df62c0837c8d9b16041b483d708261b341be49778b0a1b323dcc7b9121522965d48dd11779223e5d789768f5f0e1c48687af0e350c76447831d1149223e18c8321111d226e18f8321113527fe4ff831b12e92efe5d1836893470c644d14bbd8b3a17fc31849a3863e268a5ddc31b12f52ee64fd831b12dd26965dc8319063e26925dcc97d063628124b6c4c50a2522a64b6832311512ede19188a0976b13543184bb3896e1d2a2d0c5230b3a151a233c5a10c0210bc26a8466976318441794baf863628025cccb991409223e18f888e914b222418d88a4975b224c4544bab8b1a17221bec02b003e0df25d1c0ad01422e8a5d4c5230b3a15da5d0c32312d50c7618e8ba091270c7c4494ba7864625da5d2c31f13412e8e158865497430c8c4b4437d86fa0dc45444b9f873e0c3a5cec04101012e6e147825c973316744ff48ef94460c844774b97883e22125cac41f07d12e4e1bb840f07a11b6e26483970db52e46212850a971f009c014823b015a2e1a5b7c0a901562dba255c4ab0dc52e2e1898a9297130c4c54d4b8586262a725c1c7831b5a059a5c0c603065e18ca5bfc5fd0c3115fe29185ff0afd2df62cf871a96f7104c1438b6f847600ac5c34b5f94362dbc50f476396be1d8a476c32111d92de63a6861896df2dbc5124b478bf21ca65a3872896ef1c9c5bac7370b7d2dce21285be96e317fc2cb863096df288415c8a1c968714845a14b6993f627dc4fe8a03140a12a621884a90bf22da25b6c521023d1c1e37a870696d7007c0f84b699b16186232ac4130b9115fe32a857e8f771eec30d457f8a4616742bf49ed870e360246bc8d713d92d9e2c8872087330e640f4c1e9061d2d9665b8cbf0c5e32f25afc74f0d75195632a872896bb0e641ff45d1809e17421d2c3a50a692d462fc8d589197232c5a84b5b93de0c5c4594b59813e027411d802702692d5e18987d295872b0c2ce8ac891a32d54190831311a12d564f483171155235e19088d691970c64190831311952d4e2fc85fd13bd22b64f5831711592d465a8831d0622228a4f6c9ed062e22c25a8c8a5062e278234bc1770d2d2d3e20987c4910b0e144424745818a1d123e0c4050f810f7602883dc8573164415c49138bee244a27cc18709f119be138866e8cdb03043364b2f83962cba57ac04915e92b762018adc93b713344ed4289831e0a22093c193024d1ad607186b48cbf032432f465d801219725a6c05d0c4601846ee494d8c4604e40148de901562e1c0c580388baf06344a645518aa2175a5a5c41508d61a0a5a4c4230a092d1e3a78618968b06bc47b4b4383be14d25a0c52111b92cfe13e8210965f0b6c1074b298b861e2430e478786b61e1a08cc23f023124de0df893695f70c4c18888028a6f0e2c29b4af988e636aa4a6c0eb12992bd61288541038607ba577c43b078d2b8e0c6810080e702e4203807295c317c41b98adf8a5e00b255ac5f915692b761b583e1079d2b462aa8956846b072411a4a658562161415b45b3898e29921a6c18f069916c62d880ad0b65175e2ef85d70bca17ac6ce827d04192b36021807e957b13241494ab59b2e18c24d7c1bb135d2a6617182d90be12a260f5830e950f3a14355850e816b0b3c2e5406f816a01ba327c4310c9d2a16310850a95070cac53643dd80be06fc1ee4a818bd60a4a526c4c908720a4a334c7890b7d192616886688857192421543bd949a0ef253dc1f30c59193e327844a94f302f410c82690c7a1d64329800300ad29de0fc862c94eb06fc2704a6f84de38e2114c217045129b63dd86ba88bb11743584a658b0a18b2531c94b03fd26be10a89ae80db01b403b4a6180e2036252fcc7b07ca3132081c1bf020529362ba8754948315c42b78527061d19d602e8674947b09d426f4a3586920412508c5f90c61276e2c5807d07fd1f1e0ba87c6938f12f431649c585560d9a3b3c2bd0ecd270e10a821718e11d9e28f87330c0e3752086c2051b2a043231ac6350cf719ec3b349bd898218b24dcc219042e33ca4d8c8cf0dc51a062c18680935f09a42704983898205a24b1c1bb04ee07fa4aec1c70759255e20b83ac92a3157439d494f815602840db428985122f524a6c4af1b59251e0ba80d5021924f6027817d1ce524de1378204925f05ec086492d873601141874929834e23da489c4391223)) (q (ReplayFast.packedGroup 6 0x94c50cc23b14130a1c2e444478982111a502c58115360c3c12b82bb0aca27ee4ab85c8937b34b469b862f1a7111ee31189bc888f111c099847b17de0f121a3c34705fa29742518d2c88f7130461d83c707a204cc0e342bb8b0217d461c8ab1057616042948a9b061e095c2b285f508f60ddc4f4cc4d0b9119263178d2c88f700ac313815d0d36172462e83b10c2611bc23d834705fa19221edcbab1aa10aee2c0852915360c3c12b807d0aca17d42f482bb07b618b2327c31313f9116e26a8a1913f628221edc4c106af19541b442bb805600a416382bb0b910b7651684d30b3a28aa15dc5e91866178c15d85ef00fa16346268c5d0762105c260815f02ba055c2dc80a9051a116c27b82dd156232ec66b8c731a463424670835707b5116e23f864f13ee116c53f8a0513d129fe5088313154927de4fb8313151a2a4c5488a9717e62a2a22dca7f13d22ce459a8b1917ce17fc22d49e99aa20c644f44a7f95b628166a88ab506320cac26989e68c9f281453f864f15a52a6e2b28a9a9703184463085f094a717e430d8ab50e96133c6a78c6b14a5299e5c68c3293f327f44fc8d4513e9295e52b8a6693732e0462d89b919cd2f662498bd8994310ec61d4a4785e6039c2f849f1813e02741a5495f98f617224a1c9f103b6257c112894293e327c41128a4694030d545004a9b9536010c65080c901060fcc158827d14c2337e26687ac99a33a1c4d94ca1953616042fa8ca10e060dc41f987c901422e3434f4ccf862625a2541ca831569332e1aa8a6698c30b0c6304ca18b0232842e44cbf937e12344d64a83933e2a0c65b4cbd81560eb265bc9910b3a264a4d0c3131319267e4cf89a099432a6c2c085f519413136626862c9943010c63d8083099a328405680ab0696326a650c04318f6020c26685b9051a326e01c862c98f7027c05085b898d7110461d4c2f985e2ee261fc9bf09a626ea5c0cb81187d3186162802c98bb0a2c1064c4d9b4200e253cc05114f130e6619830503e52a6e61c8a6b899616042fa830514f5140e2818c4509262a6c1998a6a988b295c52e45039a56140c66f4c43883e142a620c2a5041a29843164c39808601f4575c36f073d1fa618287e91a1233ec10b8c7295d32bac2ce8ae8977b063c1a543558d762ad453687550656188456183550a0d299e55a8a6d14ce0ccc5cc4a6794d216745334a039406280655a8a0106262e6654b859d152928065cc8a0094af1aec536874b06560cbc6a78a59177a295a561cac315890d561aa8a6c95a70c445694b81843608546304aed8c26111416285f089b710dc26d860494a718cc529863095cf132c6a5802d01ea0f2a42dc85b15d92b6e18c8a1095ab2b5456cc491109d2b5e61c8ac895632b5c18c8be4954b2a945584a11947228c42698a1094a72e041958a5509a6294a552c383154929fe53f838315b529fe18c8a168c9f1874573864f15b527a619589e894e729fc5394ad795ae2b642468aec95af124456b4ad5963e123459d485b95ca2b52429c80b09b620221abcd2d1a460d5c670483789a620da428c85110b6136c42944d190be134442c4c3f9a0a26e46354b89808e03fa501cb8914051eae03e87aa94bb0cbc1958a5c970b2ac455f8aa517f22b1a572cae509a62bb2502cb8514090ff626683fc987b36b40b04c3b89820cb261ccaa713f62aca56acad515ca2fe456c4a2586262b1a508ca11144a1d8c5118a1517f228c2512ca33142e2fe45124a1194722ad451d49fb883e28424fbc9fd13f627d44fb8a9d89a62fe2254c31315262a4454684a9153930de22383c6948b186435d8a44986b0c4c4a14a118706123469f47638ec62842573ceff15cd30ce263862c986316446c34c2f89221fc2424c491109130b624188088afb08842be4c2b879235022bec3c30af930a66788cff0ae63402613c5210aed30962c8879b1b252b6e56d831914492dd638a8b74983f133c5a24c1d83c2292a27dc0a109f5306e2cf8d7e9833132c1e54c17864a0d8260ac0d31d412b7e30785f10a5b14b456f442d86fe10b2570c60f15c11fce24487f28483164412047bb8bf21eea609c58307fd190e2c88642848b0314089424184821cdc38a87270efe09146064a8784ce2a1a608c0c50b7a09b4726453796fa14da3f3c7e70e691396148846109c9303e03480ae936312344d845758aea1c6a321c1dd0efe190c12043a58b2218c4722877e8493132c5e542418a4217041208249074a3032061c4d30185214626984d510a1267e2ce899e981b14842bc4c0b83ba1f7a4d8c4251361233e4678b748b1f148c303858f181307ec2a448b1891a1eba447c8b1111d26664cc831f13e9301e34d83b2980b2df429c44f788fa105427b43e988420fa2601c16302ca00fc07f487597e6210222dc52308b51ca62fd872910e92fde5fb8504980310441b44bff852a17025fec37f14812fee14a8b2896bf16445e64a1f87860dfc1fa4a1b940e286c50f83c916bd1b8e24686e297f30e0c20f848d1b1a3a1a5fbc6210e7d2fd62c886030c612fbe20883d097932f243c48d9a8d4f06f400b86a71d091b8e2188383083e2fbc74383c90dd228b437146eb8dd6112a5f9c431079212345f7c383083e2fba5f8c17300dd2fbe22583e90dd7139c3754bed89b201ba368c6d107d12eee21185910b7d2d7600e802b073d) (ReplayFast.packedGroup 6 0x1dc153823681a705940b4806514a6037c3fd8047007200f61b8802c806300c40a984cd09821604019815d026e16040ae81570b0205741128565007a171460b824e807b1b3425181970aca093c1928361054e08dc01e80d31b261d54310850709a618bc16e830919b500f62548501007908962c0856506be057e0af8ad5044a2f920afc1570b9216340af836b0baf140439e415f8baa057c38145d5956a134c3468693062a25ba2bfc49309222aa2280cd930e9a1ba418a89ab134e19dc4d944a995422adc5618c2b15890b7654f8abb1572107c2ce8d42857f0f5c2948371061d00c626684c10b0200cc0ae856500620d8c192824f849e2b545f283dd0d1a1752127c15702ab093c15f8b39158e26fc0aa8a38857f1e8c390424f81a6364c390874b1a9e366426982dd063e26d2018c03300622b545f2858102ba13042668565044b093c1ee415597ce2c3c59a8b27044a0afc0aa43dd863e2682127cbe50d1a034a018c033006216040ae84c1099a055e0ab861d0e9a1ba41ee81a1862a1daa0abcb1f02ae2cea018c565006217140d0836480630c0425185810066057426084cd0d9a159401887a31a0232bc127898d062625c2018c4a301a615fc192865106ca0a9c25482371a3a14046348d2119ba328c68d840319aa0134018827907c619d22bfca6d121e3542254c2a706b208dc254450189e6175c0c686131b5a038c27b44a98a020e7e32884a8857700740158b9e81a7034c5188313157d057e18f8a1082bb0aac1314157967a2c4c5f98b3282ab0f242bf412b86022712019c2bb0bea160401984cb0c5a188c2f2812b0de21b3401c815506b607ca0aac2bb0bea1604265862d0072179418780430de205544e2865f0105055615d85f50b02132c3168039032a0d6414b806d1286294c0ab412b857617d42c08033099618b40f9812b06b20d6c14b81570bce132c0aa85410525055e1e6813b02da18ec2b281a0825717d42c084cb0c5a396c01c40d38e06134c18a8b84807b2ce43718c2880670aec2c0813d007a159409584c1098e13340af815d02ae00cc021839f0056250c2c0857b0f9100ce2c0856506a20c3c294852b1286034c1b38551094604dc65d8cd71a1231cc670803319f5250e155825d06530f641b240d387ae08e406983590b920686146805881a70d441b285c50aa2034c09bcbe5063e30ba069c4a301a604dc19484a30342194437189430e05243e34682dc8f472b0c189831512e11c0e4d489bb135a30fc5fc46e3937e25640ed8a388ca3194434683070d2727944f386e313c51a36189831f0ccf32dc4c584d30ec51946183873c8bab0c7c65f432999b231d46858ce3006633020d0c30715ad04de66a8c691a0633746598033842e00ca069ccf119da30a46588cd301a633f2095c5810aca0d4403185bb027a17d431685e503e60654187870300720d641ad8297079a383409b8163027617540b6814101aa194427e81a10d1a1a4c6ff8e1b0256199c036823d00ea097414f83750fca0ca2036c67300d919464878650826f1c0c01c8de114a635f403e823900d900f615d83510b0216ec2fa80411d3a04dc26381af186615041e681f300ee159401e805f02aa04ec0b683010f06009c06e81eb028208f4155804f052e0d941338e0d0c760d044e584010b7114f62b9822c826f15042c085f50aca04dc0af862d09461e0c01480dd1b4d04de2b282bb0bea281401e8627099a057409b82ab138a0d9429e8a9906010f765598ac10cee2a9a1b5ca25147104de2c087a2807b3a7402083510b0216ec2fa862d0c46068c0f98077026e00f44c481eb047a01f415586cd052e00e406c826712b60d6c1b5819f02c638346f0829f019e0f743584989826e0d4409e81c1033e09bc529816302760d6c180812d059e2622529c02b004e188c6d68de1015628b65c68038940b159415d85810bea179c2ec862d02ba1e8c4e285810aca1e8c155836506020d0402c89768f4701043d1470585e60bc40c781168577267c15d84cb153616042fa8705140a17a43164705899616042fa8705061d281654d82bb0b0217d429e8a049457132c6a58298940b132c502843905320c140f9846f0be1281625084cb053227f62f3862c93f7124c53849b7883e0e0c1f744fb813a13ea4dac9b70b3a26d24f4c2711311267e2c085f5187126763118c3293370c7c4cf4989861a30524c0c6490e42268a42dc28d0b7120e631187ac906f10541d647e98bea11ea22dc45b13f91e966a8832b0636263426a8988895334843178d1e8207040c2548b688f47020c2bdc0c912bd111e4cd899c857716042b282bb088e15ea324c311063632da2bdc9fb01920ac405683ac888f0aec54d858115110d3652b84cf18760f0c1a6899f062a2e621a6c6bb0e9a1c9c1a68a950f462a5a1a6c6bb0e9a1c9c3d28a690af626021a3c30d0fc1040e5728af7114a2bca069c0d302050aee54d85650b0217d403e82bb068e131c61985e50c460c3c1eb825713d10d1e5588a050a560aec03c807d00c60d1c223802c868f281429e807d057628141eb852b00f215942c085f5145609741528c410aa2057c0ab83af0bda17ac03187e9069a216c01680ed02220d1a1a6c3d70bda17ac1a6802d01da0444665883710710d362f685eb06aa00b40768111069a11c417e864914a51fa625187e89457))) (q (q (ReplayFast.packedGroup 6 0x38606f80e1078d1a3626582928d170a1c11d449d893a170a335c0350cd516de14685b68cef130c35146638cc60a6a33ac6150ae119ae10d80568ccf253409d466592f21946189899487f309b46df83f8822706f411f81128c9f203440484d5103119260e48283041517ee20783770765175e2a887cb061d175620684070a09166e027805105ad150e2c2825c89af166c26b86308a6b17ec2ce86308973188c2608688888f35445e68325088d0ef61de861688b7148425c854308b614d2112c591044a0d941478bcc8aff2ddc2bb403d809200f229dc7150dd214e4165844c8a0f157427a4503965e0ecc603802b05ce083a280c4bd15dd12a621288ce85830b04169449d8f12186222dcc0d03aa088412e4447851e0d82209c58915020c3a1fec1d104750fe6136874487ef01f41fe43998b160e62099c4c102650e7e25e871883eb09e40fa437d809e37621b5c3f90c560fda1aac69d0cb2015c00281fe869b01743e3434b8dee296207dc0471afa03ea197cc210c590ca61318261054608ea126c0a9015616da032c06500c6093217ec111106e11f215dc4930eed091e6fa8038848710c422640b393f629ca019c43b087e36b2018c03114d615940188305006607cc66f403380620c142c085f5006629ea03dc1811b5900ce018830500f608f40198581027a1304263824303ce091c12887cb0576128c05942bb87ae0da401487830575090e2c08242857702ac4a78c3c816717145588d191a6a34246568c731a7209bc0df85730165090e12182a58a560aea123ca1904bd090e1308263054a08ea03dc56500f5055e189857e80f701ec018899e82ab0c444b3407b80622694018807b08fe055c0aa82430e322ac2121c03113460554018807b08fe055c558878108761c041c9839b0df632841e284cf029e091c23f8242848f0c142fa8bd90f021d8c5368247064a140c6228ae8834b124c48f4155806201ec23f815702aa2ac414c84390cd60c645f14155806201ec0ab803315620e4c0aa81a4848714ac57341a582ca253c1d6415587360e4c032847f15ce009c6d680ab09e901ee2b2807a820710e4570407b8bea160403d80310066040c6b08d6507222e8c53341038bea160403d899d0205024614b80910251040e2c08031177e055c01885810bea31340d285c880f7090c2b2807b02ae00cc2c08103072a0ffa081c0311346055418d807b0062040c5c9836b194105560ab82fd00f600c4081843b05320a4c25080f701ea1e042fa8a83099e32841be802d0a56091c1a681550a01040e081831b111e0c7c4ff832f168d040e081844715050bf601889a300f60dfc018832905fa32842678a0085fb0bf418d81039506040c1958721136a134c3d141a5834a326a17ecd930e9a1fbc17e832f911e266418f8a48865300c46c9837f07860ca43a682fd8c820bf4327864106262e544fa42fd95162e54549407b80f600c44d142bb8b020aea126c09b01462f5a01ec069007901ee03d8242848f188c1a5415f82be345c652824719ed090e01889a482bf057c11f824b1945057e64f824319e10556197832b12fd040e333898c80f70ca40aa8157006616041fd803302ae05542c0807b0a820ffa03dc157006600c40af815502060df403485810bea0ffc03d853b049a116c17e81db062a278217ec3151261093622d82fd093a327c1268cf685fb188c17e834b98c20bfa17ec45b05fa33cc1268c9c820715942c0810307860fea036c297007201b40ca4155806226941a5803102aa15941cf8355099e31ac1aa89810c5e1e921cfc5f50b0200c42b2834b02ae31340aa8a03099e31ac24e839f093a280c30e875309ba0dfc4fc8413064a266c3904413899e12a21a5c03106fa0b744d280ad01560d2c2098bef094612a2280c6490e4112a618289bc88b7333c4c2439f88b62e2c26a845b06262a3a194c31906220c6c4b3415f82be055c41c415f80620ca40a98157006616040af83fa86d7133c5014329806206940a982dd0072055c3d64133826630da184c27b046d0bfe220891085bb0df41e84153815a054a0abc4cb098e055c0188ab082af131c01884cd099613040aac565134a27dc0aa89a306aa18bc0ab4225864a35420d2c9f10ed1054e05082b0806300cc2c085f50062131c0d78c3302ca05a40a987fb0da500c601985810bea00c4265862d0c4608941558dfb034908962fa8581099618b431181530252089414b8091007219540afc37d170d02463398091048601da0a9c5f50c5a1794069815f061d00c601985810bea00c40a9862d0c460b741558dfb04be00e45b78b8f17050b760af84a3044a07e414b8129185e090c03b81c3047108963118df5034b35dc01c415f82ca05a4529866482a700c4019858102a60aac0f3825f02b708ec143897682a7133426081530aca16040af41578baa175a0a9c2250062054c0ad81a5027a0d7c1ae813706a2055c74784a305ba0b3c66b8d19197627a469642dd90da045466b8d091a3234b417f8ccc844b00c40198581044a0aac0f3832904bd089609b8224849f062c6d642258062055c3c1803102ae1334260803302c236b40c5818d06ca093c112886710e2213c43a885e849f20cc1898816844b128c74785650b8a0e7c0aa4157804e1a2a018c0330b0217d40ae80310c5a128c0fc8129032a30bc1258247052e) (ReplayFast.packedGroup 6 0x9c11d8c87037e1a5c191866e83bb077464b840919222d3c1d941dd88f20eca08dc11b039b02fc649412f8476321a08dcc9901c631fc0bb8191190a014402e80d5023604bc1488461039a118c0718c7f02ee11e42388c97192a18bc3e08c92839b00a41d7412f81ca038c206840b192e32446bd85fa8237028c097860f0c22046a097c5451932038c63f817703223214028805d01ce039406a80cf0052006c0138b6316c217c4293823b190e06fc18681cd0cde08c411e85731922137c148884f1c0e04bc0f784a5190635ac0ee8c970c5e2b2a0e6c05d01aa033c3548e3d1c0e3a6c097840b094a35dc64841918d5a06420dbc55f0ac617c20c8c027041503560c88265004e082c0c881b7193209e406a41b7832209940138338832332141378c8704ca063e013823a824305fc09082e11919062e0518116830b06145b18b610396073423488ba830b00ac1d7400d82f623c402780bf04e2321c329800d0c7a09d464285610fc906065b18b61076e323c1b983bb192a15442ae8469075d04160bd804f017e00040018035020a320c57887cb0ac232640b8c40704f238c20b5cc8d02fe05c464b8c81019632340bd8c7d02ee31fc07181711902028c1af8117036e13b46d6411984e614f2051cc47192602fc0518c8501560eec1db8c95191e13d43418b4b0a8a15542318471192e326463e810f04ee243c1a68c8d031631fa085c47118f902fe05f8c4681a33264648837715a102ee13785a88147311c05180d10306320405d804d0322325c0c78c8d042205ac02b88f1021619246438271021f1014649410b8d5a0342051c0d10152028c5b18b61006a00dc6418c8f03820834105861105d6043c3ab40d18d96034206ac8511919034663e821102d602a462380d501760344172810b0ab2196402b803512a2320a06acc81030a32340c38c97030231fc0548119041a082c2818545059e32641e9840d04f219f406a80db08da02f40fa411999020614646818118fe08440e48347190d034662382110176106c64c8503038207246418c87006a015c329865b0692386c0688119191903460b5818b09620344083441b988e02ec0b584f90d96106c0008003006a0df4641826d04e616a664484659d1e321a20dc2110d9602ec0b5841b00ae0034325441b809a08440b580bb0d9619fc6de8c7f04f2062c64642e5988e08440548c9508ca325c0c6818718fe320405d89510d9619fc01a8c82842305ac0548c470aba1cec10687e50422320c2d48c87059e0b9464c805f04e631f464582df0836324c6408671017e0604068837c8a0702a419c41198232140a2d4cc830436140e2d48c8889f310342058c970dfe32420fac1f5191111ce2de8c92883702a420d8c470176323405580a916c62d8427c8c830436322464585a9193209e42ae820d0fca140c643846308e6017c64b840d0ba116a605580a90b8a155c2da44f981522542198c64900be321a06ac0d500ba05ac05483308963155c231802b0767105c1d9412784e632641338c890aae049a0d4c0cb03510a0e23584f8818b32642de8407018a151413280ad08c61cb463e804f02f6243c6428283190e143c23685a50b5215cc3178c91192e12c46bb490f82f6013c168810d1c62399c4a5801104090436006800f02191cb61d3872c8963233c231847918fa15142588c7f121e322413289111925243e132827d04fe321464681bf05a2243a488c0c50699243e1028d95128d233e26f8c98917732541dd8c46911f324c2018405080e324464b8c9906ee11e45e341278162311c64980cb1902049c642809f041a00ac05083ac8ce32d8c5b08403080a324464b84730bf5049e02f816f04de085c1148671147a0b3c20284071916323464b8c9906b2049a43ac11518f9084e4288557042509c602f82711c610b9610b8c8b05ca32123abc3730ead21b61ac8c8a8d5b0b94645422d84e608b435685a490a30b7c645484f80be29d2421cc870b97172c63f4787818a324a26fc407192506e6134805109c239340dc81bf047a08cc643434589be31f2090c16b1086320409080e3023631fc0bb8c8d06b61e1c04f8344908705b435a8c7e8e5b09e420383ab075a118c23c84710a8a325c64a862f02fe16a43e084610e59154e1898e848a9b154c2a648398b1229023fdc07502d11fc62c188ba8fdf2ee423bc4910926210a18dc7c7062a0c6c4f0446988de11a42f8447388e611dc6ce419d817606723e7c7f10f9e03bc3f547c786320c7c18989848f6f2bec3dac81f063220023d2c7b719891e8e3d18cc907ca324a3d1c3e707c232423afc2730ebd1e0e21c8bae8f03108c28547778b16356a3b5c4bb07891da6220822a8ec716445f542c7805600a4163474587fe0fec1bf83c30e1d1bf62c486fc83d316241cd81e88e7b098406480808a2b06bc28a44d190a2134443343f9818a0fe217bc61105ed1c863038c08844308845cd4719851e116a34fc5f70d3d1bfe235820285e717dc17882f3031e291c48981168dbf1bfc36f4703876e349a335c4c9072a0a62160c1fb058111760ba816d18ad078e05e8267037a00d411f821b053611740f146638cd6086c33146f78bee188c4e346f1945a0dc401c46ef8bf21ee2371c90d09222f02351c7a70986125402382988d3b35fc21786ee8d2710dc3da45b78b2215e21e3c4190b6d)) (q (ReplayFast.packedGroup 6 0x41c07586531bee042c4e68c8482170b440fe41078026027c623821904163212075c0130162015c62340e781b602fc63e8c8d188e086c0738c8505a21e42073c33101b7036c04a8c8481cb004c050850681b70b3c05f8c7d191a05ec00980b10142311c0268a3d045208646418c89192603160628e3106fa252c00883b7040a323c2a284f4818b017c23240bf818a046a009c01301b6105405f8c9681b7036c6498c47076e1a0c64740db8026324c62380c518fa05f408640c59926311c23880ea8027324c623810b06de039c64380671926004c05180db075a1d6c05783ab191a0a1c06240db9926036c6238013012a321410c8787082e103c64c8c910b7a018408383af0a8a03940dc8c8c820f311c02680130f0e02546428269081e324410c8415192e1f0c3578c93082e32642de82a106a2039c64380a308c6041c3708c8c820f004c04a8c8504d21e1c623804d01b6103c6488061024612cc10c8415192e1f0c3578c93082e32642de82a106a218bc33684e9190213f44a740e79926036c0098095190a09a462382190f0e0134051805f037e213c28785450d5611b41db8c8f06de1bec4ab83ad1922326405685730b7a0fe411885a706a20cac3428c8c81cb036c0098095190a09a462382190f0e0354051833f059e05aa06dcc93021e325c0098095190a09a43c38c470432223c0728c8d080e100c64c8c9100d20dd204acc93012a02b40738c46812b025464940bf8242322a04ac55d020d004e6238c89002632142ae80e88027324c64480a302e2004c2038403193232441408c0e802702540b88153190e09bc02f8c471916324c05f8c8901b601340518e31129624dc167811919320a040098151015d046664480db02a6321c1378c93017e311c026809500be38c44a58937059e05c406a80a30232324403480af04fe32340b5c2d110e9046664480db02a6321c1378c93017e311c026809500be38c44a589371ce61aac09184b5037e04642b9827f0b5608c41998c8c812b05c40a98c87037e322c64480db014602540b5827f06b202bc00982b7056201a464c85bb047a32442b9822c82e3054c64381bf04de311c6458c93017e322406d804d015a100420a840f082e325c6488c9902320486090817d18f904662b9805f024639cc25a86ab0b4a04642dd823d0569054e6238171042e320c6498153191105c664980bf1912036c0518c8b02e20f540ba8401082a103c20b8c83192e324464c81bb00c2258c13b8dcf030a13820b8cc8b192602fc64480db188e01340518c8700be09bc537894b1b9e05c40bb80af080210547398c97030b048449e8c7c82ef321c034879302ee32420b8cc8700be02fc623804d050209fc64c8c8d02d605c20bbc555193215cc3ca417599263224623815395ea042e1db8c8e81b7324c06d8013193205d464285450df63244205806104ee311c02680a316c62d8405f810b04f60f5453282b1082a094464b8c830c5a085c01a83bb192a36f40b98c810a22253a085c0bf01b6004c64c8175190a151437d8c910816018413b8c47190e06fc1db8c8f06de13d41d7883702a6325c11e811907761aac64a893d0215036e0ba8c850a8a036c2dd85c5054e0aac64c8c9304ee02fc05184df188e01340bb86fb082a324464b806110da3234317817f024612d43af8309190d036e2a280db056a02b427a8c8f19260edc62340db854615140ba8c851926028c37d8177082a036c20b8c9881b7325c648840300c202fc1a88c47009a09dc4368c8d0c5e05fc73980db067a07ec34c896082ef1ce405741758a8a03a4623412f84da38c208dc0d50315041e0c2863681d32cfc6498c8b05ce0b6c0c040e598fa05ec1a240e384fa214410540d581c631f40148b6316c203540be8175192e31fc20a80e481ab038c63e80e902ee321464582d1191a311c097811b0a8a0b3c06a80a3031e041c3478c88820f038c63e8c470236151406a80cf00521e1c10c8191082e0d542ac8106832303543c3812f023615146238219109e321c0718c7d01d20b4464682cf035206e40c8805d06a2172a0d4c473193106463c381b90542003c53186b2831f09fc1428c89190e1e1c10c884e82ef157408d412f823615544674107866a041a08dc029075a038c63e80d5019e100420a840f192e3244649817d00c202fc3ac802908c60eba074c0e9082a325c0718c7d080205f464980bf019e03542078c9100c20df2074cc9300520eac0748c9708d622ea086cc9708d603ae1dd8c9481d302fc01483ad0a8a0eac222846301c631f406a80cf16c62d840be84051cce01740868c7f190a03a40db40e7876e141c64740e581d203ac2a740e381c602b407380e500522d8c5b0854e81c7038c63f802902ee046c0bc8c9708f20eaa08dc021014605dc057812f19021e140e68c99035232242de8407031e02c408d8c8d032232140718c7f00ba07740dc412f839a326426f80e318fe05b40ee818f0042028c0bb80af0162064464280d5004e04ba0eec1770052195a097c84f025d07360bb811b191a039c0728b6316c2153442d417782ee063e0c88c8502363234623821919163afc6444177831e321c0718c7f01ce10542078417192e08ac6488c99094e15cc4a9411b8236039c0728b6316c21534014811b039a038c63f805d01aa05dc0c88c8500a2077473986ab019e) (ReplayFast.packedGroup 6 0x8aa0c9ce3b0dca1d0c0c98b448563130439242858b220a12070c1d10471011e0708046854f132c38083cb087e01ea150c2a1054e0f8c1f08ca6854f34bc1f38ca881d303a452f83e107ce312a150ccab1a660f94698407b80f6059a073c5ef01cd03260648084812f173c04b429b8b161a22148c1df0ecd0a1e2c5807d04c10a1632687190b8105a61cd892d052501ee03d816885070e3c08c41178cd2185a06ec0dd022d03a60748c488503162434f409580fa025213ec4c30a2509ee10d8c6684eb2274190897884e3164c20e85be84df132c185425b84b616fa134c6290a2508fe28d81870a250136026803882d718643a6872702d608fc2bc426588ba31640b78c5484b70f842bb413186420c7c098424f888211f2077c7d701de20520b0c16102d21304127425987f62b341fa42518a3e2372119c80d091a201a09cc1391bd200a465e4231892e00da116c26d0baa3702088c4230b8503b62f685eb022203b2115c4390e5508a642687d901de205a10bc2b704b5084e2f185db0bd217bc1fe421196b60c4c19088d881d703ac1e2420b8bee1a02093c5ff024d081624184668093132c02441ff8c022ed20fec5f70f0507d620a828283bb08f418d40919bf602420e6c2ab0a8505762c2815c839712f436a40c182b203020e4c4390d4507162c2894283830b1452341bf880e30420ddc62305fd06e61618bc4836f031c3624045808a0712023c0f901fa011c1cf41a981ee03d4296419d8716123c36f41918aea35120c7c4970219062e26a8634830b161434f41818c12147c0fd854a82fb14c42b6417b8c0e0b02083c5850556041c0ae411b8b2e046a0bbc5830ded05d65b885970eca19345b94171840e074a0b5c79b0c31054e2638d8882a3131c28a41458a3e1c820a1c4c30936144a09ac4c50a2d04be077844e824f148c2ce8548824316445ba890a82371f9c2df411989920a62087c05f0f9903fe02384571afa03fa086c4390de60a64023810b86de0e82083c1ed03e21614758410586262502081c313127503ce20c885a8127104404940eb826a04e40c6832c81d331e41f18c7681cf1a6c1d540e58faa211c077881081c72fd406dce45121503562c88c0c81a3059401f8162819b01140208166818b161437b40c1818e00fc0404049818221cc02487db092e0c8451440498992210443884bd0986012423f846310be134443784370d26191c302404988c621c406084bd098611fc433841f018a159c42f84d110d60e1402440c5883e12ac59940c18fb6030418b8ace81831f6c06080c507920332060c7db018203162648321142d030606280c1019b12f41908a32818b130c1908a3a818311fc20f80c107d603142e686170eaa052c54240c58296051428587070959030636e86d909ce1d3c37a870d0c2e142c0a185cd095902fe212841f161502ee2c287f0816b11e463540b1884616fa051c4c9174d025e1c58532812b162c131409386e22e1a046c029003e03e202ec2ab06c101361e380f280930f243688692806f10e433540358b120c3a017c4cb17bd004e2e9871c8023162c3d5400f8bda177c178400d851a1ef2002c3f30df1000e060812e80030004167801100063212000c005002603340088c85000202fc63e8013001a32340078c87024e320c0e080e2801f00346468011190a003c05f8c7d188e001400980b101aa028c0e4803718fe19fc0178035190609440f5400d8026324c0088c85001e02fc63e8c470002025c04980b104f2041464c80570ca6003451a40378f7e08cc6d684c10ff5004664580bf18fa311c0028013016200446418035000209d4646826919120d6400780d501460bec167867f18fe1efc4c18dac8023000413480ba801f00046238095190a09a413b827504de085c6448c99191a321c6418c8b06b217141288258800b000400980cb191209ac6468267190e09b464c826904263212000c0011926101c20180d08003003c0008c8510a2000e009809f0d7d0006008800f017e31f400980b1188e000c644803706a2000432c865b009a117c70d8c81053605bc191819c8003004400980b1188e015c0248001000901361ad8c8a806f00440078037000a012600980bf18fa05bc640878502fa325c62383b7191e0eec5a58c94800b000c6448011017e31f400980b10142311c0268e311b7a29e44a5800508c618e40ff4037817e31f400980b1188e017c02e808d190e31fc05a879c8007004400780bf18fa004c0588c47019632040b7879d19160b3c1ac800300be01744214003817e31f400980cb190205bc05880a1188e01346de8003006e1d640248c8e8023003c6238219042e32246418c8b06b20044649404988c61a0a008c0130142026c62380d516c62d841db8c8f077615040248c950746187c27a868306de0c0c6308102801f02fc63e801301620284623804d191a05ec0078c891926004464282d1045203146414011801e322406d8c4701d2324c49081cb0ab60602007c0db188e003c10d8219020e320c0e08c84801f004c0588c47009a02fc63e8c8d02f6003c718894b15e218f432980a101ce323c0728c8505a20cfc0858545002224bc231868681cb02fc63e8c8d02f6311c02680130162003c31e865301ce039464740e7988e00dc075400f81b6323405f8c7d0026027c02f8001001e321c0738c830386)))) (q (q (q (ReplayFast.packedGroup 6 0x2464191848f016204443c085930b2a066c0cc8dc0876f204c2fe86190ea619341db846b06460c5c30a8a410b12259a1dbc467102617f430c87530c9a0edc235c8a7071e22da1dbc37f0c3201c4191874d0dd217d4235896b0b12124417383b688d71864191874d062e1904232896688d318643a68641141e11944ba446780e217f430c874d0c82281c1b984658b12103a1b7c36f13b9117e19088be88bb0c8c4b243bd86e60c8418f82e70779116640083170fa110fe190831311710ef67438894876f281c7438a0a825f0b9c09742ed868e08b65db8964822f08b448f40c1836e030417640718c2a232c0988071039a192408b82ab085901c61de8071076e10fc2498321118510fe1db83bd00e210fc249845c887f0edc09883bd00e2124c2fe86190e9a19042c4843f081f108430a8458876f103c30e875309ba04c42c4861514820e6c1db864906fe0ef408b845f08ca0c844744465884a0f04594821b043233aa22fc3bd081e01c422ec32111c5103e30e874d0c8204c42c488cb0c2a29041bf83bd022e01c41a8845d081e18743aa86210ea613743a68641047a117a207c61514fa1084207445d8c2a04c42c48a4106fe0ef408b88cb047a0d4422e84618c3a1d54310875309ba1d34320845f8766107c5e183c107de05cc029832100dd11760388131077a162430e874d087e17f4320845d051e108424e445d8c2a1114210843f864223ea1dec3bd0ffd10de2c4861513ba103e21f8b28877b01c408b88cb026218542fe86190e9a19041de8437081e162430a84150842116624e843f851e11121dec117119604c430a8437087e17f430c87550c421d4c32688cb06a20ef445988a70efa1dec13643bd8262162430a8a4106fe10fc2fe8459142610941de4459826210fc2fe84578c2a1624520837f0c321d3432083b3083e0f2a222c26300d62ff41f7443f80e22d5221bc1cd05561924216c3011371045e08b842d062621ea216c321022d08b61908882822f01c4098823d11960d440d2891f0f161e3443b8915123218742fe841f0eaa188462181990336045c49180c5123a0b3c49341178c3a1d54310841f165208b408b428788422fea125c06d0f5905a6125828680e3130c2fa81310b121cbc17382bf0bce179401c8169006a36a41db86c501b2192403882628837226c190831f06c2227c1928b6686e70dcc45444198922288220ac493146d04c60988374881f124c506427784ee225c18f88aa84ef0c8c190897080e709dc039412f9d0e04bc48e440d91023a1c43f42ff86520bfc11d4085810a31ec0644409861e101e2c0856e869f12447434217842e0d3c46d4217862a0c5c44f41d383a617c204dc06700c6026c052821683a7074c6a542578082095a202caab155a2abc2008a50833b24d449c819d126510065bf8bb30b1d0ff63f987f6819303242e443f9836a0d921fbce87160101fe2bd807e87c72bfc1678afc87c316e42e443b988fe1a441f043b78e7a09721dac3b516360e0c1c38b10876b0e141c38b0285cf188c173411b8bfe046a146c3e3051905b60b683b507720eec69243b598de0ed4636416d876e31c209dc16d02de04ec3cf8140855f13c427782ae87d71e8c3d28cc282c305841b243e59c3e067a1f0cbd907c10f8e1f18c65077234321f1c3bb076a318a13dc27b1386317c10c8cf684f7341c13d8cec876f1c0c694428d98ce343c1db8d10836b027c05481b4849b0a3412643d3884a0f4a1f0c865090e215a1eac0ad1cb90f4e5fb85c287a3081c17943cb82960fba1e3c6d718c2244a1e2c7150e4e242c50f8c2682671d442968b80807b02543cc89db0022070c01e8133171d0ece2498c431b063532176c30f0bd60bb204bc0970a7509b621180b10f022d242e185d504da05cc6f741018a421ee4080877e875b148c2ce8720874716243f443a18d9e309c36482730d4d0e3e2c8885c802f1484299842d08b1000e00b800286fb0ccc5b342ad81ee03d436b42138b0a027c156821304b903be077884a820307541bf810081a7189c06943778c4a089e131822704c10c462b28838850f02f4331420386222002080c2870afa0fda075c20307e9037e06f83d10156040407542b38d760a143a9425784ae0aca1bac34911120c5445143738642224a1a3c321068e222a1b7c32111910d561aa8899062e26421aac323062a23521a7c323132d0a9e13787c9054d06860d0874086630cc418a834d86262592198c97f063e273a0eec33113d60c544b941558f8e07740aa896886930c8c18b8966868f0c7c5db42f185e209721a2c62d04bf0c040f940c7818e097a19fc0df0e010cf62c586a4867313ec28b430386060c6a19ac9dd0626296a18dc979062a27ba126c24d069d09d613a831b064622ca18ec03106390cc6189831f131d0b461c982d086370c7c13a430d8922212a185ca1310260f245174303863e1942082c10512450bfe04f86c485a3149c1cd82d085fb03e417dc61305f90bc65ce825e85d72184247884485cf12ec31640eb8a02104406fc43b097a03ac06f83c485cb0b94189831f1211062663581890ed10b9648b8315120d0b6e2fb8623087617c2048ca6101210b462fb8d4b17010b3e2fc84d31b0908ae0e48495074208aa162c807090a2022160c8590912219a0e5c3c3039507060e08704856f0d0c05742b5892a) (ReplayFast.packedGroup 6 0xb94001c5fd00e2014c001805b029202c408b8589057e18643a58d8f0221045e24983dc8163052402d8071000603bc02985fd0c2e1d2c6c780b10b120afc088c20f050103c62658035055a104a058c5fd0c2e1d4c326831f06060c4c4c98987131a2eec4cb405b80e21edc00180ef00a618540d7867906020d8c71d832504fe07cc18f828117aa24a42678a6d0ff9000e02985fd00e217d408b858902920afc00186190e96363c1078c3302ad000e08b80ef00a6066401a852700060c4c20240038bfa185c3a68053057a045c0cc80350a3a272429385f50b12052415f80710e96363c10780f1186610c413b8003161210045834003886a10cc2fe82bd0c2e1d2c6c7859b0eaa18843a9864d0e9a1ba432086b90c2a08b41c68449059a075c3c0811101622d2402d81730baa000a13bcb2308022c82116c44f05960c0467c419981e2052403881170b1217d402982bf0bfa185c3a58d8f041e30cc07786170e9a19042c48199081e2c1457f842507c5088630a856e83330dfc30b874d0e4e1ba42c4844b1d0e173c0cc8b09161a309411085b68333066430b40f180e21edc08b85890bea014c0a482bf0bfa185c3a58d8f041e30cc1a880ef027a17f430b874d047a0af4078837f006a1474293822d139103c62fe86170e9a1ba4078819a845b17f430b875309d609dc2188b1d045a2c0213bcb31165a0eb4595419b87ee2c2a078c5fd0c2e1d34374819b0eaa1884320822d089e3a1c0788b25017e2f0c1d98bed07dd08b658b8b15083e0b3a107c039064a2fa40f98e1f0eba0a5a0cdcb311d0e2c720a6c5890a561b5c03c83288293045c097c3a300e1045e029831f00a6045c3db83130342111c4c9411781de1944029406f99a226aa029c5fd00e21edc40980ef022e049c30c87530c9a014c5068a13142e16445b940538bfa03bc03887b7022e049c4098351027a066c2fe86190eaa18843a984eb09ba1d34320823d146e292c0a48527006a10541bf8bc3083e0f041d983ef09b2014c03741178bfa03bc09780710f6e204c30a83010dca054c192847f168a133c536811712fa0a1c525414994960eb452141278b12204c2fa81af18660b9c15f812700721864192874b01b2353c18583c90e46285a097c813022e18643a98303034219343b18bbb12e1049e51782251465045e4b58a130ec6285a077c0710c2a00c2072cb5313be185c3c48bba80e303bc03880e5054a04bc08b85651196049c43f41178642045a093c2ab024d04be03880e506e5045e077807101ca0a94465891b025e0dca072c11700e203940778565054a083c465861502920aac190842d10f1052608b80e5068d045e07280ef122a01c415288cb025e08b2072c5fd119601c407782a5022e039450e86170e9a19041ba815d00d604bc48c89b7123d04be1558565024f083c30a842c81cb045c07780e510ee159445781fb0bfa204c24886170ea613ac09388b681cb045c2fe80ef0b0217d424886170e9a1ba40728919070604ba072c0ef022e01c424885fd0c2e1d34374875309d6204c2b28149141e0e0c072844e829307ec291854a822f01c408b85fd01de1594152820f11960d4424886170e9a1d5432086e90c420c840a4887d11060e0c20f844f18862f0c1f7831f01e22fc20a4c35102920c7c190889711220e0c13b4149855626e46b4827a822f1244465807101de17f430b874d06421ba42b282a5041e16042fa861505ce045c155842d10fa0e0c2064117863e0ef41c1889081df045c1b78071022e03bc4768a2081df17f403881170292284c20c861707061d3437480ef089d052608b8149064222cc15e85fd0bea18643a682750dd2162417388f30862272428e803506fe124422541498bfa0524190811704ea28dc22b8a12829317f408b88cb06a2240447d88b3110e18642478753063e09d4275814911fe0eb44824149916623a447d8527006a0dfc230411780e2045c0a4814d069e0c844e88813064211742fa858905ce275421883c905da1ca44ec434f918e228445e83470bea162417388c108620f24176872911890bb6293803506fe124437583e88293045c0388149029b117c4e941498292045c19089d705da2744247861d0e9a190421184368293045c30a88bd1186123c211861d05da2ca43a68589051e1904222411782920c8403881170bfa053208bc1490bfa18643a68321022e1d4c27586e90bea0edc43e88e7063e163c44888e50b12149c173803511c20dfc1a744478c2a16441808446876f05242fe8313063e0c840cd888c822f17f40a48117064201c40a6c8df03362eb208bc1490bfa186419087530c9a045c47188e716e616444754117829217f430c8321057a1d2c6c7859b0eaa18843a9864d11960d440a68779022e123c136414d829217f4190807111960d4430a831f029a0dfc0cd8897185e09de18f8460833718640ccc74d0c8211920a6c5fd0c320c7c190875309d6232c1a8814d0a4e00d42488277070611820a6c14d11f223f424784231792240a0a6c58f062623520a4c5fd0c321d4c3268813076e052445388ab177622da0a4c81311960d442fe861908ce0edc0cc84010c3201c4191861517ca11a4293814906fe00d41c18ba082931d54310874d0dd219042278149029a066c5c88a0c833710841f7419990261d5431087530c9a1e2c3c68877022e)) (q (ReplayFast.packedGroup 6 0x16c30a803102a6000c184847709960aec5ec83b90de60e6c1c980f515ce1b5c019405b801204c415486150556162452086c50006002c000800902620aac147830d10922d7c56c405388720e4c17d839b07260f1a00ec33f0e020e7c1b880de8013000423f80030bea185403d8009099600742c4825d04c6019c749807901e20e4c5738c610a56014c5ec86f30376056415f806100b5014e2c4825d00ce03c42fa8052803b132c000847f0006185400e82bb17b20ee430986f307360e4c07a8c610dae0f1c16d862501010076042805a801301ec000847f00061854098858904ba098c00e80670182149c2b28611062207a41c986c518c202845ac82db06d2002203dc0010c2a01ec043858904c60974000861510922b64056830d044a06dc52040ad854a056a043c0010c2a04c403dc7ef08fe36cc0a88325099e29b456c406b829a00b4019c0710add002e005856e8037132c00d80f700f50006000803300d6132c2fa80870b1218b41d182bf00720d640f9408d862601be18f87ec80d71854019803100020a3c2fa80870b1229041bf8b5d1afa0234194806b08f601bc74080ad06262acc5608ac917e62a9a056ca1b142e28ec5f98a3280df364c3a686410dd201bc05f408d8b1217d426381af18660b9c06980050072378460140878c2a00cc0188001051e0c0c0d0806f984a204a019c001000600cc2938131055200d4362806f0017162413080670a4e00d430885f503d20e4c63083291d260b6c15f8a6100160742037c1310b1200cc293803500020aa4362826105462d7411d40338002185409882ab0add000600185f50002149c30880870066162412e8263006a1ea403c8aeb07263a4c63082db0df2018403781f305e501be1ad80390501018626585450c5a0a5c0ca80d9079a067c0fb80610276100c4d7405389961cbc0d78db302a60f6407f8a5302c500ce0438003000201bc04285650a4e17d430a803300a62904312836100920d9c1a0834300e206ac3cb80af015a0ea42504053800600040378797011900ce0438003000201bc04285650c2a149c2fa8797011a2904312804900e200cc0d580ad094210e4576868d01ee014a056c2a701ee28aa019c4cb0c22149c2fa836505b20d0c16f8032811b0e6c1c986110a4e17d463082db0df201b4168804900e1021626586110a4e17d471d81af0cf236cc16c834305be19cc04286250067074c3a4803301a101be04386150006000403785651482023425182e50aba09ea046c62b0c4a149c2fa8e3b035e36cc16c83430e92354c6018dad095e06ec24f815080df2d7404385f500060004308808d0472159430a8d7d06fe18742518b890e9a1d543748621008605840af8197060601bc29f847a80df2e44037404380862baa046cd7d098e38ec0d78db318060b645c48de102c2010c34a4087800600042b285270262162412e8263006a1ea43628043036e0284043839317a631845ac80098142027c35b83ab03fa002414b80390cbe2704132863a810f2d7417f40858bea18b41738081857e01b2038c2c302e1014e1d3802c809318443398235047208dc07081cf015a0bdc23a80e68003012c00080030c2a012400ec0530ade16241318085038a00744af808080a7162413185f509861cbc17385e5010e00d436281b706710126029807100a601242c0808506cd014e0588053009318542b78581016202140248364810b06d46b883e08093000c05885810166000437b8085011a185419280490942057c468821701861eea024c34305c20b8c19285810dee17d430a843909ee02dc20485e50c5a0f6c02440b788aa092a059c67307f208da058c0010b0202340368676811b160432a82dc810f1e9c0e48439092a023417e40018002012e30a805a8003012c30a80010ade162412e82a5038a06d411d40718422234410b8355084a2f22000c615080e18542b786150096128c152823906a216ec04280fd0a62057c3e78001196232cc65a803b037a099c05b829f0d661ac431f8e3d0aa60792025c6150096016e018856e80a709d420d837480971854203805b0c2a0c3c295804b04ba1a2c2e4856e809701c402d8003061e14ac11c80fd0096006c0438053027203b2025c05b01fa18542b7830f0a5214ac042804b0f2e00b202dc05b044101c62fa82e680a70d4430a849f00a5016e2c086150062257c362815d0c2a00c42c085f506fe06846c9874d0dd20ef41ba405382be1f3c65a8c53196232cc05e821b03c60c4c089400b88a618b2001c0710c2a000c02d8589099617d41a240038006002c30a80b30006002c077834b066a01c43db8351027a18743a987550c9a188402983130f62293c52a87b304d9014e4e880e513ad002e03887b70bea131c07781af00a6016c2c4862d057e00e4192824d0676054c0f980d9032a0f343ae82f500c2102c09d82970162002a02dc0030661014e001807107460cc2001c0710c2a000c0298031020a17f430c87530c9a016a05fc30d03360fb41f78111079202fc5924111883e2cda02dc05b0626204c49381a506f9016e49f8945071e24ca029c07100a611fc0a987b680a703bc03884c70bfa17d430b874b1b1e014c2c4805b0f6e0afc0d7862d00720c94126833b024e054c15e8be903e603640ca83cd05aa0d6417a8061081605bc14b80b18a8a26ba02dc12f00a7) (ReplayFast.packedGroup 6 0x131c13e80fd0452331466383bb18a101c613485190a26189c014c0db15a208bc3058029088611f40c182e9022901b62b2813f0a2618ac187852915a1019626a867b03fd018e240880c8093132c0c7404583aa0002021c33302f500be3f083130fbd00b661a892480130024308802f0b0a00b426585f7008618743a68715010a0dfc4fe82928087161426585f708fe306413786f30bce0dfc61982c10dde0202017c0490a6207b4021402d805a14c402480f7021500b60248009099614c430a802d0532179c0178001030a07b2017c4cb053210f421c85e701ea03dc2fb8305012a081c0e383aa805b012400485310c2a01140328305005a009405280a700c500b607b853108a217dc00480450c2a0124032830503e606e40f880f5026600b41098154805b03dc00480450c2a14c4024845100ca0c140f980f50bee06e401681f1005e082431b402f8bee185418281f301ee2e4c1d3802f0b6630cc04185c7054226e4499831312310196000897703d901162fb800901ee03d422880490a6218542d785ad008a0c142d685af08a214c40318065013a27c403683a701b901b62ab82ee80cb00942d685af0bee07cc03283a7005d019605781a7186602ec0c6892880c71144265806300ca08ac1d5406381ea03dc2fb81a918c200b45c08207145a2ef45d84045800220fc0f6804500c6041c5168075056d01260bb80490db614c40048071041635dc01c801103de07cc03682df14c101c62fb81b91aee00e4008867300e1012629880091aee160c1cb84cb0f42352c2f385f700220124038c1ed00e1019e262858300ce1722069c5f501a5036e2aa83b081a7161c6aa40958bc20252068c5b1064d0336291857e813f16243f2820d0bae027c17840c7818e0bc2061c623097e0a6a060c39501e1014e24a82b51b4a014a05fc495006d02f638885fb075e0de419640b79c5e2dc2058c4d5015b14143988b708157165c6c340a989e60802006c00d0fba077c3f540978936183204ac5eb0bde070203cc537016d01762c880db0c65016e1c2819104a1006e24685ff09aa1a72006c1e11815002e05480ab0b7100263db805b0c2a14c4004800b001a15c403e82ab02ba03143cc81c3003607c2006c00b00b6002402e800d0b06082c2ec807903e60d6c1af80390caa1bc203cc4cd157a0564609400d80f21d3438a800d06fe02164858812801b002402d805d035e01e43a6800b06a200345268084801b017402d8159001213341ff800b00b60024266835100ba06bc03c874d010a10e414c8159029e03dc07a87970bee18940068adf058e0ea40fa87c506d5021638a8097102606843bf80ad016202141be834c810b19940568c1c80bb002c004861500ba097c105405d810a204a006c61502f9002e02d8009099a002c03e800d00ba0d7472b8799012a1ddc36381c3019a1b0202ec00b0c2a14c402e40798d7618642fe881c80bb0c0402e8570808b018c022400d80b600240058615001a01f4266816505561b4c3638798801701e41a88813001602f40d08303015a02c41be8330817b01e400580090b06016c03c84cd0c2a0c042518c23065d02160d08225060501e602d86150602064a031c02b16d5003629885708013002429886748013016c30a85310002018c41f82ab001201e41ea8977001a04aa031c1ed0001016e465805b00c60212033c58d0789016e46b81310d761d4c02d858b050a084435d88d70262016c2c580670ea502c635d874d0e2a1dfc29087530c9a1c9c4ca89670b222d7c5a185b703b209142df40ad8d761d3438a831f102614843bf831b0bf216440b5405b80b602c4056405b80b602c6058832101620c5c05981d5017a35642908812817b17f44e740b18166075405e843f0bfa02c205ec8a10bfa02cc0ea80b18c321d3438a80b0816f0e2c22640b38002232a050c09b08b1025e1fe831f17b901c62978070810f10f4141407b8c02062a023c4bd008e1c0203cc1ab00f501ae04b88ac809725dc098400180960004189883480c70c8418988da800301ac05080430b0a0aac0008185018a0d5c01c832507b5000600080a10086012c03c86bb0e9a1c542fc8063016602da031c6bb0e9a17e40198313033a2db455640018086012c050800100c6021c0814063808602840258079039a0aac000861505d6040c7498062816f0c4c0ce40b38626077c3bf8aa281630e1429c40338e2a00ca056c31306422332050c04b01370c845ab409786260c8446940878556073404381848097012c40c4085810a22da043ce9307ca0a5a042c31713e50206431848910a9012e025806b800219d2025c043009601ac409407b86020d9a03cc2ab1b660c9460f8a6c80d71aec3a9858500cf0aac5d5845a80c7128c13d40618b22096a02dc8a7062e278a025c001101d010e0d0804300960b9418f86bb0e9a1c5418981df0efe264a025c04300960b9435d874d0e2a1e3c409404b92d61aec3a687151682204a021c00103b900d62cb885c80670e2c04b400b8c2a04da004c30106c1000630a8003000200240058527006a159404d803303d20e4c63086110a4e0c140f983d105a100ce0048527001600d42c48b5d0086089a005c00102a9002602588cb0003000423f80030c2a002402d803102a600cc2c48a410fde0e6c1c9800b00c6094c573802700d500ce000847f0012))) (q (q (ReplayFast.packedGroup 6 0x6640c8019101a000c40780290012204440b85ff0a3e094438987b7096e025c2a587ff03f61f7a00cc3df103200b44078019004e00e200cc01917c100e61ef802d101e00e42b58816807317e473a87d106922f0c26980388077204c012880f1032006440b85f90c361d4c27585f90aca16844084039818a202a012c8190032002440b8025092e07e405140258012205c406880700da02144058623174d006601288170ad615a44078811007208cc04180188073009440b8569102215ac0418025102e15a4408856b100a008c261818e804b0024249880f0006203200dc025100e2024031880d040a1d5400d8d93102d006e2b4881100360e1c03a4025900e202403186010c9e203440a8039101e10946cf80ad004a205a01cc8150c9e201c4d8880c803320344028009102e0e1420f802d102a004c404864f17c200640328b4907a609e4384870b06a61c5432086450a720fbc0b483c0805b201420f83850012205c29880291022094438d805b0b32188440483ef0092063c3e884bd029614244054029901e00242b488168047203c403838b04a21c6c2cc859f0c42008c4068233172e02245e18e8707861f442678c6b1015008e4078009102e09443898d8f09321f7c10188030c1a1ffc02188008043126c0108023004b159c40840239012180426180ab099e144a010c76f0ace2044400811b0666014c3ff4013804214c400940218872125c08c837f003f0484409401990122f8403d40098f6e204c2908019102a20642fc807d16a21ee42c282ab03aa098c00086e30012201a00cc0790fd6206440985210bf21aec15987b90e9a1d4c2c587270c9a0184402401380921162007c5f3084217fc01a80ab02361cdc39f84cf0e2a19043108251101e16240408803001e0b9c429849902a21162007c589101a134c40583a30dee1f4440382330111002e00787530c9a002a007c6bb1031002e4028813071e2062002c0110fd620643b188128007000c002800b11ee012c3db400b8ad6001400185f50b8a036c56885170a3211bc1bd84430c4e17c400583670f6d002e18082d91d5d00162b28711001600141578565000616041b280f30b910016005800f09de13c42c081ad000a15944af40058ad613bc27881ad006200142c080af14120bc2005c02300320084012856512b900162b58031000604d426285810bea002c2b282e70c5a004c2f385e50bd200140148093011d002e26285810bea007c31640038b0217d4001856b001613143168031003f0014020400b8f6e002c288850d003e131c025400b8006002c0d781b1173a1eb431186cd0075002e00185650ad6160400585c9001e079c345895f00620bc2007c56b0639002e00185410aca16042dd84fd1d1e17142eb82570f5a188c1238df51256068c0fb812d00ee04a40cf8c0107ce1984045805f0172014421540038ad6002c74c800b0bea003c6fa80cb000600c40d981870b0207cc316867700e203f41148b6510e5003e2e2800a8007000c0d785810bea07cc31680d30cee144403880fb045232ec65c83bb189d000e005835d0bea160417382ab035e032c2b2830f0bae179429485c5001e034c33b8d5d07ae032400180fd04520fac5b28b12801716042fa800b007200b40388a7a807316042fa835b05ce172403987ad0bca00e418786f907e61954361402d8b02172402c828b137200b202cc56500b1002e2c085c90aca1604018895f001606ca039c5110a1a007a020c5830a821594609804100fd00360068072811f160c1fd857b04b1013e266858b009d02261c1841f0796310a01fc591179d00261c4838106fe132440c85830a421db40448a4d179600fc40b86bb16a21d3439383f507862ea440880090fa203e41918317019e0e82044c4c90b0603aa041c813101e148c40c859d0bfe160c041871f0a8d021626484bf098a201c405806d1019020e38a83c5121a132440340818656200203ec7eb00f30c5440040758ad6203a039c7f9101e076c3f14071898a131c0594069829e2b8a027c07d0e8900ee01c809112b607ca002c6270b12001401d854104aa0ffa01dc0051d2600444a68b4d0c4617a42f285dd0bce0f7c2c4823d00520e443338195033e014402782630252298401d8b7b0cba07dc193817900e5013e749819f00a2188c11e825303ee0a5c10a804f15a20c9a027c58d0b7a06fc2e48955024a2502002c5e50732188c0088589047a01a41308747023a0014123803914c201dc06c8195011201c41928289028e06f414e833b028215cc139804f021d01a62c4806880e304ec1e640698c46189c2a08d7707e90046008854113b5009e2b5803080230044266807d018216242fa862d0bce17742f285e906ee294c01480271712059a008c069002101b621888b0805718042c88ba4805317d418786250be1007e28c896d0a2618ac263802901662b44015801f0aaa105c2e281eb011e031a014c5130c4e1464134802900ea09f44b680710a620ed403681d50a2612ec2638229180a23bc121832111e901d6038806d03aa144c25d827d12da28c450a8a2300ea10c403c881280e301b428984bb098e18ac4b6851900e228fc45a8a15064625ec0f389250b8a15042b2809f02da031c14682191d3a35e4074407584fa144c263822880e3144c26383210fb101b64b6827d00da01c41da839d0a26) (ReplayFast.packedGroup 6 0x332004c835000605d44144007800620a441a8001000e20c4007881f0c1a206c3018009105600442128567015620b2008c009105600040018829106a133c26a84d3104a209c305824f0312159c37d40098002003c40f860d000620a441a8009099e13542698825104e182c12780190d6a0ac43e940098012208c0038831000626c44144009800a0004004837f0022208426481190bce0a6c0374011870a002641a80031052002441384d30002003c40f860d1036001c41880e3105d00260028003105220d4000831f0fda030c410882f00120072003c835000215a441685ff000a1dcc2b5882b005e077c007881f0c1a206c15e81fb0522007c35086bd0e3e087410f82d305ae06040a2826b00aa0cdc06b85a30eb1000e3db8001004611fc24d849910462094217800501420c7c3f6882f0f5e20ac0018011106220841c180068047054c05040218ad220c200dc5670001005e31084cf178500562b58000800f35fc37380211a9e188c41a802b104d0006011874b1a9e1d4c32684dd0e9a1c9c00b88310002209441988350bf21dcc3b8848b105e2f44391838f04e200ac01f8c2509c6109c135863d1ce6048c32986ab0132006c56e83cf077e001c00a836d00ae16dc14a8e8480371dcc01187530c9a005c418882f04e220d43a58d4f106617e43918001104a122c612826b17a2138c3b8803f084e39cc35585910e9a1c9c2bb86ed0a4a3a145ff802e802f20d441980170006006a00bc0130f6a20ac011874d0e2a20cc1558017105e1dfc0338044802f20d400d883280030004410883500461d4c326801710620e3c4174017802e20ac01880190fa5008e41a86bb106500064178017105620cc41a80011052000c41884c50046208c2c384630ee61dc42488d93007e2f6c5b38c250e9a109c20e817f04d61ba42728e8706fe0fd41e1822301a5008e00b882b106620d405f801b905200044174017814220cc41a80050d761d3438a874b0bf2008c41080331046132c417801b00120b244148495002d008e4198835000a0c7c3f686bb0e9a1c9c38a85f9020220ba010c31f013600843f6400d904200260008833000a0024418859117760ae439b8735104e1c546a7801303fe0e8c412882b0a4214cc019837f0492208a004c0090009002e1e18c6a80130004419831f0fda161425c882709a60f2445285691059000601187270e2a17e4005877f03aa0024050810100021eda005c00d01421854018800a801b0014189882a8017009400286bb0ea61d2c3268d4f004e2d7c5dd8bd1051e0c4c2678013001620f401e806a8017009401386bb0ea619343a58d4f16be17e42c8863306a62f442df84ff001a00141898013050a162c0054027804a00142fc88690a42047c017400d90761dd40064025800a00941898830804b001435d87530c9a2eec189832100261f4c0088820804717e45bc4021898e1bf200fc1df0e2a1cca00dc77f144d00661908004802701bc002400f86320012006c5f90c2e1d2c6a784d70e9a1c9c38a877f007e03545e88c250e46090421481bd060e1364543400b8c3a1d3438a80450efd0026046800580322054004881700160014004c0091032006c24b8013101a130c0078143021a021c00f800d0c061ffc04b87b6803f133c15a85f70cba0fc2006c8130012006c24b8013101a130c0078819101e006440a8143099e0034086400f8026203400d80090032205440c80210462003a009c01b0c16002424b84390032205440c801f100a108c009880f0ace20442ff80ab099e134c23e880b0df602d4023401f8012006c24b8019102a206401b880f084a004a00dc019102a006c00f84251019007e00c8815003e203c00d88191012180400484c30936050c11f851b08422014011837f004a042438b843b00d21dac1e1870f1025009640c880f0032205426780090822204c006c591074a013419e800c80471cac1cf8af8803f006c0048019102a159c2128421101a201424d8143010e20da00dc8191012002400c8815003e203c0108567101a006c408401f9026006440a88191012180400485910a4230c42bf84cf0396214a00dcbe10161003e21088048013003c4078819100e0024402838b00322054210801e801f00244028019102a006c40c80231022003c03e40238ace006e40b80090032002c40a40099032008c0128817058a0024407849f0b0e17d400d84c514ed00960118809100e30b4012880f070e009c60d871a804f00944078807121a204a012c023100e206400d8c2d098a159c40880bd1012006440a88191016214c05b84da804700140118019102a20641198025101e159c408859701a2034a012c005004608cc3fa8807070e1edc17c87ff102620643018019102a0174199880080470014403881900322054011880f004a203426284990fbe204c0fc864305361faa012c019102a20644a484a880471164008807c800b205c004880f003220543ef800508b1006600c802500ea002440b8531004d006600c880710322014012856b101e00a44088023101227b45be8250804b00e422c4019804a0064402402588b200ec2b5880f005a010401288128077205c004880f000615944088a450e96353c01d88190c9e14d44094041805a193c2c18039014612e40544039902e00c4004880e805b000c4078009102e009e2b480831021)) (q (ReplayFast.packedGroup 3 0xc4c0508007000220bc0108013001220ac0018829106a013c00640098036001e050882d000e208400580091062160c41a85ff000620a4266800f104e134c3188761002220ac1e2882e802320b400480151061003e0038821105a0024418858309720002005c835105a16744174007905a0024418800708fe000c4148001083e15ac415888504a2016c1e1871b104a005c0038001092e208c0018829106a2a744138c6b014100260038003105220d40008009099e13542698825104e125c411800f104200d41c187370c820fa400580a0801f000c414883500121354412842509a6209c22084cf0b2e12fc196882f0786) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31087 : (runProg 6 (evenMask 217) (s31087,get4 s31087 0) p31087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h64 h68 h76 h84 h90 h93 h99 h100 h104 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R Z5348 u90 90) u117 117),Z941,Z941⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,(R u57 Z3030 57)⟩,⟨⟨Z295,(R Z4913 u84 84),Z295,Z295⟩,⟨(R u71 Z1165 71),(R Z5493 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2243,Z6886,Z2243,Z2243⟩,Z3443⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5051 u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5714,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2463,Z7563,Z2463,Z2463⟩,Z3754⟩,⟨⟨(R u71 Z733 71),Z5209,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1715 36),Z6108,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R u126 Z2809 126),(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5379 u90 90),Z1023,Z1023⟩,⟨(R u36 Z2042 36),(R Z6554 u28 28),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z4937 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1207,(R Z5535 u93 93),Z1207,Z1207⟩,⟨(R (R Z2293 u76 76) u100 100),Z6976,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3509⟩,⟨⟨Z606,(R (R (R Z5084 u84 84) u90 90) u117 117),Z606,Z606⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5818,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2512 57),Z7684,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨Z782,(R Z5243 u117 117),Z782,Z782⟩,⟨(R Z1761 u100 100),(R Z6196 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2839,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),(R (R Z5408 u90 90) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2121 121),Z6692,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3321⟩,⟨⟨(R u7 Z342 7),Z4958,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R (R Z5565 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2384 126),Z7141,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩,⟨⟨Z654,(R (R Z5112 u84 84) u93 93),Z654,Z654⟩,⟨Z1584,(R Z5960 u68 68),Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z7839,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),Z5305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6284,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4883 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),Z5432,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,(R (R Z6808 u28 28) u68 68),Z2188,Z2188⟩,Z3375⟩,⟨⟨(R u65 Z422 65),Z5004,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5628 u117 117),Z1373,Z1373⟩,⟨Z2418,(R Z7449 u28 28),Z2418,Z2418⟩,Z3677⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6030,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u99 Z2658 99),Z3882⟩,⟨⟨Z882,(R (R Z5327 u90 90) u93 93),Z882,Z882⟩,⟨Z1925,(R Z6364 u28 28),Z1925,Z1925⟩,(R u121 Z2956 121),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,(R Z5364 u90 90),Z961,Z961⟩,⟨(R u7 Z1992 7),Z6480,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z304 7),(R Z4921 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),(R Z5507 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,Z3449⟩,⟨⟨(R Z517 u12 12),(R (R Z5059 u84 84) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u30 Z1450 30),(R Z5728 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7593 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R u71 Z742 71),(R Z5226 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1728 36),Z6124,(R u36 Z1728 36),(R u36 Z1728 36)⟩,(R u126 Z2816 126),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R (R Z5389 u90 90) u127 127),Z1041,Z1041⟩,⟨Z2050,Z6572,Z2050,Z2050⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z330 71),(R Z4942 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5544 u93 93),Z1222,Z1222⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6995 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3522⟩,⟨⟨Z620,(R (R Z5088 u84 84) u93 93),Z620,Z620⟩,⟨Z1555,(R Z5822 u127 127),Z1555,Z1555⟩,⟨(R u121 Z2541 121),(R Z7723 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3805⟩,⟨⟨Z794,Z5266,Z794,Z794⟩,⟨(R u99 Z1808 99),Z6224,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2850,(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1087 30),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2145,(R Z6723 u68 68),Z2145,Z2145⟩,Z3328⟩,⟨⟨(R u71 Z363 71),Z4963,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1293 30),(R (R Z5571 u93 93) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u126 Z2391 126),(R Z7158 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R u30 Z664 30),(R (R Z5123 u84 84) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5976 u68 68),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R Z2635 u52 52),Z3854⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z6304,Z1879,Z1879⟩,(R (R Z2928 u104 104) u128 128),(R Z4645 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4891 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5439 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2217 99),(R Z6825 u68 68),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3384⟩,⟨⟨(R u65 Z430 65),Z5009,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,Z5633,Z1377,Z1377⟩,⟨Z2426,Z7492,Z2426,Z2426⟩,Z3708⟩,⟨⟨(R Z704 u94 94),(R Z5195 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z6044,Z1659,Z1659⟩,(R u116 Z2697 116),Z3886⟩,⟨⟨Z909,(R (R Z5333 u90 90) u93 93),Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),Z6392,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2960 121),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5369 u90 90) u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),Z6500,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z311 7),Z4926,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1187,(R Z5513 u93 93),Z1187,Z1187⟩,⟨(R u36 Z2256 36),Z6895,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3472⟩,⟨⟨Z535,(R Z5071 u84 84),Z535,Z535⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5741,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2493,(R Z7623 u104 104),Z2493,Z2493⟩,Z3763⟩,⟨⟨(R u71 Z749 71),(R Z5230 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z6160,Z1744,Z1744⟩,Z2827,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5395 u90 90),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z334,(R (R Z4948 u90 90) u117 117),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5549 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,Z7091,Z2336,Z2336⟩,Z3546⟩,⟨⟨Z626,(R (R Z5102 u84 84) u93 93),Z626,Z626⟩,⟨Z1564,(R Z5836 u127 127),Z1564,Z1564⟩,⟨Z2560,(R (R Z7743 u28 28) u104 104),Z2560,Z2560⟩,Z3824⟩,⟨⟨Z804,Z5283,Z804,Z804⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6244,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,(R (R Z2872 u117 117) u127 127),(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4868 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5421 u93 93),Z1103,Z1103⟩,⟨Z2166,(R Z6740 u68 68),Z2166,Z2166⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R Z4972 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5585 u93 93) u127 127),Z1358,Z1358⟩,⟨Z2402,Z7309,Z2402,Z2402⟩,Z3658⟩,⟨⟨Z680,(R Z5165 u84 84),Z680,Z680⟩,⟨Z1606,(R (R Z5992 u28 28) u68 68),Z1606,Z1606⟩,(R u116 Z2643 116),Z3861⟩,⟨⟨(R u65 Z856 65),(R Z5316 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z6328,Z1894,Z1894⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4735 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨Z269,(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),Z269,Z269⟩,⟨(R u7 Z1143 7),Z5466,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 Z2224 99),(R Z6835 u68 68),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3390⟩,⟨⟨Z460,(R Z5032 u117 117),Z460,Z460⟩,⟨Z1389,Z5644,Z1389,Z1389⟩,⟨Z2434,Z7508,Z2434,Z2434⟩,Z3719⟩,⟨⟨(R u7 Z713 7),(R Z5201 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6060,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R (R Z3993 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5338 u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1956,(R Z6412 u28 28),Z1956,Z1956⟩,(R u121 Z2964 121),(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,(R Z5373 u90 90),Z976,Z976⟩,⟨(R u71 Z2023 71),Z6532,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4932,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1200,(R Z5518 u93 93),Z1200,Z1200⟩,⟨Z2274,Z6900,Z2274,Z2274⟩,Z3498⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5077 u84 84) u90 90),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5772,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7648 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3780⟩,⟨⟨Z762,Z5236,Z762,Z762⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,Z2831,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4831 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5401 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z6664,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3317⟩,⟨⟨(R u7 Z338 7),(R Z4952 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1234 u84 84),(R Z5561 u93 93),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2347,(R (R Z7132 u28 28) u104 104),Z2347,Z2347⟩,Z3564⟩,⟨⟨(R Z650 u93 93),(R (R Z5108 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1574,(R Z5848 u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7765 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨Z811,Z5289,Z811,Z811⟩,⟨(R u36 Z1833 36),Z6260,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2877 u117 117) u127 127),(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4875 u12 12) u76 76) u127 127),Z194,Z194⟩,⟨Z1121,(R (R Z5427 u93 93) u117 117),Z1121,Z1121⟩,⟨Z2183,(R Z6764 u68 68),Z2183,Z2183⟩,Z3355⟩,⟨⟨(R u1 Z404 1),(R Z4976 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1368,Z5615,Z1368,Z1368⟩,⟨Z2411,Z7366,Z2411,Z2411⟩,Z3671⟩,⟨⟨Z689,(R Z5176 u84 84),Z689,Z689⟩,⟨Z1637,(R (R Z6012 u68 68) u104 104),Z1637,Z1637⟩,(R u116 (R u99 Z2647 99) 116),Z3868⟩,⟨⟨Z873,(R Z5322 u90 90),Z873,Z873⟩,⟨(R Z1920 u117 117),Z6348,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2952 121),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4906 u84 84),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5485,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 Z2233 99),(R (R Z6858 u68 68) u104 104),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3425⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5038 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,(R (R Z5649 u117 117) u127 127),Z1427,Z1427⟩,⟨(R Z2452 u127 127),(R Z7523 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3737⟩,⟨⟨(R u7 Z720 7),(R Z5205 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6084 u104 104),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2741 u54 54) u61 61),(R Z4051 u84 84)⟩,⟨⟨Z922,(R Z5343 u90 90),Z922,Z922⟩,⟨(R Z1973 u104 104),Z6440,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3019 57),(R (R Z4778 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,(R Z5350 u90 90),Z942,Z942⟩,⟨(R u7 Z1981 7),Z6464,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z296,(R Z4914 u84 84),Z296,Z296⟩,⟨(R u71 Z1167 71),(R Z5499 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2244 36),Z6887,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3445⟩,⟨⟨Z493,(R (R Z5053 u117 117) u127 127),Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),Z5715,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2472,Z7574,Z2472,Z2472⟩,Z3756⟩,⟨⟨(R u71 Z736 71),(R Z5221 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1723 36),Z6112,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 Z2812 126),(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5380 u90 90),Z1027,Z1027⟩,⟨Z2044,(R Z6556 u28 28),Z2044,Z2044⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4938 u90 90) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5538 u93 93) u117 117),Z1210,Z1210⟩,⟨(R (R Z2294 u76 76) u100 100),Z6978,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3517⟩,⟨⟨Z609,(R (R Z5085 u84 84) u90 90),Z609,Z609⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5819 u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7693 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R Z783 u12 12),Z5245,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1762 u100 100),Z6200,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2842,(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4861 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5409 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6700,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3322⟩,⟨⟨(R u7 Z343 7),Z4959,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5567 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z7146,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨(R u30 Z655 30),(R (R Z5113 u84 84) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1585,(R Z5964 u68 68),Z1585,Z1585⟩,⟨Z2611,(R Z7845 u104 104),Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u65 Z843 65),(R Z5307 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4467 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1128 u94 94),Z5435,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z6810 u68 68),Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1374,Z5629,Z1374,Z1374⟩,⟨Z2420,Z7457,Z2420,Z2420⟩,Z3689⟩,⟨⟨(R Z701 u94 94),(R (R Z5191 u84 84) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6032,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u99 Z2659 99),Z3883⟩,⟨⟨Z885,(R (R Z5329 u90 90) u93 93),Z885,Z885⟩,⟨Z1928,Z6368,Z1928,Z1928⟩,(R u121 Z2957 121),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5365 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),Z6484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z306 7),Z4922,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5510 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2250 36),(R Z6891 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3469⟩,⟨⟨(R Z518 u12 12),(R Z5065 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u30 Z1455 30),Z5729,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7601,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3760⟩,⟨⟨(R u71 Z745 71),(R Z5227 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,Z6136,Z1729,Z1729⟩,(R u126 Z2818 126),(R (R Z4125 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5392 u90 90),Z1044,Z1044⟩,⟨Z2054,Z6580,Z2054,Z2054⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z331 71),(R Z4945 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1223,(R Z5546 u93 93),Z1223,Z1223⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6996 u28 28) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3524⟩,⟨⟨Z621,(R Z5091 u84 84),Z621,Z621⟩,⟨Z1557,Z5829,Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨Z798,Z5270,Z798,Z798⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6232,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,Z2851,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4865 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1088,(R (R Z5416 u90 90) u127 127),Z1088,Z1088⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6725 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3333⟩,⟨⟨(R u71 Z368 71),(R Z4966 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R (R Z5576 u93 93) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2393 126),Z7203,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u30 Z666 30),(R Z5124 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5980 u68 68),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R (R Z2637 u35 35) u52 52),Z3858⟩,⟨⟨(R u65 Z851 65),(R Z5311 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,(R u57 Z2939 57),(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4893 u12 12) u76 76) u127 127),Z247,Z247⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 Z2220 99),(R (R Z6829 u28 28) u68 68),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R Z5011 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5634 u117 117),Z1381,Z1381⟩,⟨Z2427,(R Z7496 u104 104),Z2427,Z2427⟩,Z3712⟩,⟨⟨Z705,(R Z5197 u90 90),Z705,Z705⟩,⟨(R u1 Z1666 1),Z6048,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2703 116),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6400,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z969 u67 67),(R Z5370 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z6512,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z314 7),Z4927,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,(R Z5514 u93 93),Z1193,Z1193⟩,⟨(R u36 Z2259 36),(R Z6896 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3473⟩,⟨⟨Z538,(R (R Z5072 u84 84) u127 127),Z538,Z538⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5752 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7637,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3775⟩,⟨⟨(R u71 Z751 71),(R (R Z5231 u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z6168,Z1746,Z1746⟩,Z2828,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R (R Z5396 u90 90) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z6600,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4949 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1230 u84 84),(R (R Z5550 u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2342,Z7114,Z2342,Z2342⟩,Z3547⟩,⟨⟨Z632,(R (R Z5104 u84 84) u93 93),Z632,Z632⟩,⟨Z1566,(R Z5837 u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7754 u28 28) u104 104),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R Z805 u76 76),Z5285,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6248,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R (R Z2873 u117 117) u127 127),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z4869 u12 12) u76 76),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1105,(R Z5423 u93 93),Z1105,Z1105⟩,⟨Z2167,(R Z6744 u68 68),Z2167,Z2167⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z4973 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5586 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z7316,Z2404,Z2404⟩,Z3663⟩,⟨⟨Z682,(R (R Z5168 u84 84) u117 117),Z682,Z682⟩,⟨(R u30 Z1608 30),(R Z5996 u68 68),(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u116 Z2644 116),Z3862⟩,⟨⟨Z859,(R Z5317 u90 90),Z859,Z859⟩,⟨Z1895,(R Z6332 u104 104),Z1895,Z1895⟩,(R u121 Z2949 121),(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4903 u12 12) u76 76) u127 127),Z270,Z270⟩,⟨(R u7 Z1145 7),Z5471,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2226 99),(R (R Z6844 u28 28) u68 68),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3415⟩,⟨⟨(R Z461 u12 12),Z5033,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,Z5645,Z1391,Z1391⟩,⟨(R Z2448 u127 127),(R Z7512 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3722⟩,⟨⟨(R u7 Z714 7),(R Z5202 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z6064 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2735,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4775 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,(R Z5374 u90 90),Z982,Z982⟩,⟨(R u36 Z2035 36),(R Z6536 u28 28),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4933 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,(R Z5519 u93 93),Z1203,Z1203⟩,⟨Z2280,Z6918,Z2280,Z2280⟩,Z3501⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5078 u84 84) u90 90),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5777,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7674,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3782⟩,⟨⟨Z773,Z5239,Z773,Z773⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,Z2833,Z4221⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4832 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5402 u90 90) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z6672,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨(R u7 Z339 7),Z4953,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R (R Z5562 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u126 Z2377 126),(R Z7133 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨(R Z651 u93 93),(R (R Z5109 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1577,(R Z5852 u127 127),Z1577,Z1577⟩,⟨(R u116 Z2589 116),(R Z7787 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3829⟩,⟨⟨(R u1 Z814 1),Z5290,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1836 36),Z6264,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2878,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4876 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5428 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,(R (R Z6796 u28 28) u68 68),Z2185,Z2185⟩,Z3357⟩,⟨⟨(R u1 Z405 1),(R (R Z4978 u93 93) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1369,(R Z5616 u127 127),Z1369,Z1369⟩,⟨Z2413,Z7394,Z2413,Z2413⟩,Z3672⟩,⟨⟨Z691,(R (R Z5183 u84 84) u117 117),Z691,Z691⟩,⟨Z1638,(R Z6016 u68 68),Z1638,Z1638⟩,(R u116 Z2648 116),Z3875⟩,⟨⟨Z875,(R (R Z5323 u90 90) u117 117),Z875,Z875⟩,⟨(R Z1921 u117 117),Z6352,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z2953 121),(R (R (R Z4750 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z4907 u84 84) u93 93),Z291,Z291⟩,⟨(R u71 Z1158 71),(R Z5487 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2235 99),(R (R Z6869 u68 68) u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3427⟩,⟨⟨(R Z488 u76 76),Z5039,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5651 u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2453 u127 127),(R Z7527 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3738⟩,⟨⟨(R u7 Z722 7),(R Z5206 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6092,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2743 u54 54) u61 61),(R Z4057 u90 90)⟩,⟨⟨Z926,(R Z5344 u90 90),Z926,Z926⟩,⟨(R Z1974 u104 104),Z6448,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3020 57),(R (R Z4782 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5351 u90 90) u127 127),Z943,Z943⟩,⟨(R u7 Z1986 7),Z6472,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3032 57)⟩,⟨⟨Z297,(R (R Z4917 u84 84) u117 117),Z297,Z297⟩,⟨(R u71 Z1169 71),(R Z5503 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,Z6888,Z2245,Z2245⟩,Z3446⟩,⟨⟨(R Z514 u12 12),(R Z5055 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5716 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7578 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u71 Z739 71),(R Z5222 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1724 36),Z6116,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2813 126),(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5381 u90 90) u127 127),Z1032,Z1032⟩,⟨(R u36 Z2047 36),(R Z6560 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z325 71),(R Z4939 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R Z5540 u93 93),Z1212,Z1212⟩,⟨Z2295,Z6988,Z2295,Z2295⟩,Z3519⟩,⟨⟨Z615,(R (R Z5086 u84 84) u90 90),Z615,Z615⟩,⟨Z1553,Z5820,Z1553,Z1553⟩,⟨(R u57 Z2525 57),(R Z7707 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3801⟩,⟨⟨Z787,(R Z5246 u127 127),Z787,Z787⟩,⟨(R Z1764 u100 100),Z6212,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2848,(R Z4272 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4862 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1081 30),(R (R Z5411 u90 90) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2125 121),Z6708,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3324⟩,⟨⟨(R u7 Z344 7),Z4961,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R (R Z5568 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z7147 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨(R u30 Z660 30),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1600 u93 93),(R Z5968 u68 68),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2613,Z3837⟩,⟨⟨(R u65 Z845 65),(R Z5308 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z6296,Z1876,Z1876⟩,(R u116 Z2911 116),Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4887 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨Z2196,(R (R Z6813 u68 68) u104 104),Z2196,Z2196⟩,Z3378⟩,⟨⟨(R u65 Z427 65),Z5007,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5630,Z1375,Z1375⟩,⟨Z2423,Z7489,Z2423,Z2423⟩,Z3696⟩,⟨⟨(R Z702 u94 94),(R Z5193 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6036,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u116 Z2693 116),Z3884⟩,⟨⟨Z889,(R (R Z5330 u90 90) u93 93),Z889,Z889⟩,⟨Z1931,Z6380,Z1931,Z1931⟩,(R u121 Z2958 121),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5366 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),Z6492,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z308 7),(R Z4923 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R Z5511 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2253 36),Z6892,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3470⟩,⟨⟨Z519,(R Z5068 u84 84),Z519,Z519⟩,⟨Z1461,(R Z5731 u127 127),Z1461,Z1461⟩,⟨Z2484,(R Z7607 u104 104),Z2484,Z2484⟩,Z3761⟩,⟨⟨(R u71 Z746 71),(R Z5228 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1730,Z6148,Z1730,Z1730⟩,Z2825,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4821 u12 12) u76 76) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1046,(R (R Z5393 u90 90) u117 117),Z1046,Z1046⟩,⟨Z2083,(R Z6584 u104 104),Z2083,Z2083⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4946 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1224,(R (R Z5547 u93 93) u117 117),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6997 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z623,(R Z5094 u84 84),Z623,Z623⟩,⟨Z1558,(R Z5832 u117 117),Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R Z7737 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3822⟩,⟨⟨Z799,Z5275,Z799,Z799⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6236,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,Z2857,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4866 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5418 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6726 u68 68) u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3335⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4968 u93 93),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5581 u93 93) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2394 126),(R Z7253 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3654⟩,⟨⟨(R u30 Z669 30),(R (R Z5126 u84 84) u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1604 u127 127),(R Z5984 u68 68),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 Z2640 116),Z3859⟩,⟨⟨(R u65 Z853 65),(R Z5312 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R Z6312 u28 28),Z1888,Z1888⟩,(R u57 Z2940 57),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4894 u12 12) u76 76) u117 117),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5442 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,(R Z6831 u68 68),Z2222,Z2222⟩,Z3386⟩,⟨⟨Z436,Z5018,Z436,Z436⟩,⟨Z1384,Z5636,Z1384,Z1384⟩,⟨Z2428,Z7497,Z2428,Z2428⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z5198 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),Z6052,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u116 (R Z2714 u84 84) 116),(R (R (R Z3985 u12 12) u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5336 u90 90) u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6404,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R (R Z4770 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R Z5371 u90 90),Z971,Z971⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6516 u104 104),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3071⟩,⟨⟨(R u7 Z315 7),Z4929,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1195,(R Z5516 u93 93),Z1195,Z1195⟩,⟨Z2269,Z6897,Z2269,Z2269⟩,Z3489⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z5073 u84 84) u90 90),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5765,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2503 u128 128),(R Z7638 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3776⟩,⟨⟨Z754,(R Z5232 u93 93),Z754,Z754⟩,⟨Z1755,Z6172,Z1755,Z1755⟩,Z2829,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R (R Z5399 u90 90) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2093 57),Z6628,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z4950 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1231 u84 84),(R Z5551 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2344,Z7124,Z2344,Z2344⟩,Z3548⟩,⟨⟨(R Z646 u93 93),(R (R Z5105 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1568,Z5845,Z1568,Z1568⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7755 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨(R Z806 u76 76),Z5287,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1829 36),Z6252,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2874 u117 117),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1108,(R Z5424 u93 93),Z1108,Z1108⟩,⟨Z2173,(R Z6748 u68 68),Z2173,Z2173⟩,Z3352⟩,⟨⟨(R u1 Z398 1),(R Z4974 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),Z5606,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,Z7339,Z2407,Z2407⟩,Z3666⟩,⟨⟨Z683,(R Z5169 u84 84),Z683,Z683⟩,⟨(R u30 Z1609 30),(R Z6000 u68 68),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u116 (R u99 Z2645 99) 116),Z3863⟩,⟨⟨Z864,(R Z5319 u90 90),Z864,Z864⟩,⟨Z1897,Z6336,Z1897,Z1897⟩,(R u121 Z2950 121),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,(R Z4904 u84 84),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5481,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 Z2230 99),(R Z6852 u68 68),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3422⟩,⟨⟨Z473,Z5034,Z473,Z473⟩,⟨Z1392,(R Z5647 u117 117),Z1392,Z1392⟩,⟨(R Z2450 u127 127),Z7513,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3733⟩,⟨⟨(R u7 Z716 7),(R Z5203 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6068,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2738,(R (R Z3997 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5341 u90 90),Z917,Z917⟩,⟨(R Z1971 u104 104),Z6428,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5375 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u36 Z2036 36),(R Z6548 u28 28),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z320 71),Z4934,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1205,(R (R Z5520 u93 93) u127 127),Z1205,Z1205⟩,⟨(R Z2289 u100 100),(R Z6949 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3503⟩,⟨⟨Z599,(R (R Z5080 u84 84) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5787 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2507,(R Z7678 u104 104),Z2507,Z2507⟩,Z3784⟩,⟨⟨(R Z779 u12 12),Z5240,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1759 u100 100),Z6188,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2836,Z4224⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4853 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5404 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6680 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨(R u7 Z340 7),Z4955,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5563 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),(R Z7134 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨Z652,(R (R Z5110 u84 84) u93 93),Z652,Z652⟩,⟨Z1578,(R (R Z5871 u117 117) u127 127),Z1578,Z1578⟩,⟨(R u116 Z2590 116),Z7791,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3830⟩,⟨⟨(R u1 Z817 1),Z5295,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u52 52),Z6272,(R (R u36 (R Z1839 u35 35) 36) u52 52),(R (R u36 (R Z1839 u35 35) 36) u52 52)⟩,Z2888,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5429 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z6797 u68 68),Z2186,Z2186⟩,Z3372⟩,⟨⟨(R u65 Z415 65),Z4983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,Z5618,Z1370,Z1370⟩,⟨Z2415,Z7430,Z2415,Z2415⟩,Z3674⟩,⟨⟨Z693,(R (R Z5187 u84 84) u117 117),Z693,Z693⟩,⟨Z1640,(R Z6020 u68 68),Z1640,Z1640⟩,(R u116 (R u99 Z2649 99) 116),Z3880⟩,⟨⟨Z877,(R Z5324 u90 90),Z877,Z877⟩,⟨(R Z1923 u117 117),Z6356,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z2954 121),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z293,(R Z4910 u84 84),Z293,Z293⟩,⟨(R u71 Z1161 71),Z5491,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,Z6884,Z2238,Z2238⟩,Z3428⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5047 u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5709,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,Z7535,Z2454,Z2454⟩,Z3739⟩,⟨⟨(R u7 Z723 7),(R (R Z5207 u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z6100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2744 u54 54) u61 61),(R Z4059 u90 90)⟩,⟨⟨Z938,(R Z5345 u90 90),Z938,Z938⟩,⟨Z1975,Z6452,Z1975,Z1975⟩,(R u57 Z3022 57),(R (R (R Z4783 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z958,(R Z5363 u90 90),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6476 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨Z298,(R Z4918 u84 84),Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5505 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2247 36),Z6889,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3447⟩,⟨⟨(R Z515 u12 12),(R (R Z5057 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1449 30),Z5727,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7584,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u71 Z740 71),(R Z5224 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1726 36),Z6120,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2815 126),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R (R Z5386 u90 90) u117 117),Z1038,Z1038⟩,⟨(R u36 Z2049 36),(R Z6568 u28 28),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z326 71),(R Z4941 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,(R (R Z5541 u93 93) u127 127),Z1217,Z1217⟩,⟨Z2310,(R Z6993 u28 28),Z2310,Z2310⟩,Z3521⟩,⟨⟨Z618,(R (R (R Z5087 u84 84) u90 90) u127 127),Z618,Z618⟩,⟨Z1554,Z5821,Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z7708,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨Z788,Z5261,Z788,Z788⟩,⟨(R u99 Z1805 99),(R Z6216 u104 104),(R u99 Z1805 99),(R u99 Z1805 99)⟩,Z2849,(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4863 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R (R Z5413 u90 90) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z6713 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R u71 Z362 71),(R Z4962 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5570 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2390 126),Z7148,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨Z663,(R Z5119 u84 84),Z663,Z663⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5972 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R (R Z2634 u35 35) u52 52),Z3840⟩,⟨⟨(R u65 Z847 65),(R (R Z5309 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,Z6300,Z1877,Z1877⟩,(R u116 Z2917 116),(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),Z5438,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2210 u35 35),(R Z6814 u68 68),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),(R Z5008 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5631 u127 127),Z1376,Z1376⟩,⟨Z2425,(R Z7491 u28 28),Z2425,Z2425⟩,Z3707⟩,⟨⟨(R Z703 u94 94),(R (R Z5194 u90 90) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6040,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u116 Z2694 116),Z3885⟩,⟨⟨Z897,(R (R Z5332 u90 90) u93 93),Z897,Z897⟩,⟨Z1937,(R Z6384 u104 104),Z1937,Z1937⟩,(R u121 Z2959 121),(R (R (R Z4765 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5368 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6496 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z309 7),Z4924,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z5512 u93 93),Z1182,Z1182⟩,⟨Z2254,Z6893,Z2254,Z2254⟩,Z3471⟩,⟨⟨Z531,(R (R Z5069 u84 84) u117 117),Z531,Z531⟩,⟨(R Z1473 u61 61),Z5736,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2487,Z7608,Z2487,Z2487⟩,Z3762⟩,⟨⟨(R u71 Z748 71),(R Z5229 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z6152 u104 104),Z1743,Z1743⟩,Z2826,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z35,Z35⟩,⟨Z1047,(R Z5394 u90 90),Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z6588,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4947 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1228,(R Z5548 u93 93),Z1228,Z1228⟩,⟨Z2334,Z7033,Z2334,Z2334⟩,Z3545⟩,⟨⟨Z625,(R (R Z5101 u84 84) u127 127),Z625,Z625⟩,⟨Z1560,(R (R Z5834 u117 117) u127 127),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z7742 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨Z800,Z5277,Z800,Z800⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),Z6240,(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,Z2858,(R Z4304 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1093 30),(R Z5420 u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6738 u28 28) u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3337⟩,⟨⟨Z387,(R Z4971 u93 93),Z387,Z387⟩,⟨Z1341,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2401,Z7308,Z2401,Z2401⟩,Z3656⟩,⟨⟨Z679,(R Z5140 u84 84),Z679,Z679⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5988 u68 68),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 (R u99 Z2642 99) 116),Z3860⟩,⟨⟨(R u65 Z854 65),(R (R Z5313 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z6316,Z1893,Z1893⟩,(R u57 Z2945 57),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4897 u12 12) u76 76) u127 127),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5463 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2223 99),(R (R Z6834 u68 68) u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3388⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨Z1388,(R Z5643 u117 117),Z1388,Z1388⟩,⟨Z2432,Z7503,Z2432,Z2432⟩,Z3716⟩,⟨⟨(R u7 Z710 7),(R Z5200 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6056,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5337 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6408,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),(R (R Z4771 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R (R Z5372 u90 90) u127 127),Z973,Z973⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6524,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4930,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R (R Z5517 u93 93) u117 117),Z1197,Z1197⟩,⟨Z2271,Z6898,Z2271,Z2271⟩,Z3491⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R (R Z5074 u84 84) u90 90) u93 93),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5771,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7639,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3778⟩,⟨⟨Z758,(R (R Z5234 u93 93) u127 127),Z758,Z758⟩,⟨Z1756,Z6176,Z1756,Z1756⟩,Z2830,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4830 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5400 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z6656 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z4951 u90 90) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1233 u84 84),(R Z5559 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2346,(R Z7128 u28 28),Z2346,Z2346⟩,Z3550⟩,⟨⟨(R Z649 u93 93),(R (R Z5107 u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1572,(R Z5847 u117 117),Z1572,Z1572⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7763 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R Z809 u76 76),(R Z5288 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1831 36),(R Z6256 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2875 u117 117) u127 127),Z4319⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4874 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R Z5426 u93 93),Z1114,Z1114⟩,⟨Z2177,(R Z6749 u68 68),Z2177,Z2177⟩,Z3353⟩,⟨⟨(R u1 Z402 1),(R (R Z4975 u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),Z5610,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2409,(R Z7358 u28 28),Z2409,Z2409⟩,Z3670⟩,⟨⟨Z687,(R (R Z5171 u84 84) u127 127),Z687,Z687⟩,⟨Z1614,(R Z6008 u68 68),Z1614,Z1614⟩,(R u116 Z2646 116),Z3866⟩,⟨⟨Z866,(R Z5320 u90 90),Z866,Z866⟩,⟨Z1919,Z6340,Z1919,Z1919⟩,(R u121 Z2951 121),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨Z289,(R (R Z4905 u84 84) u90 90),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5484 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2232 99),(R Z6857 u68 68),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3424⟩,⟨⟨Z484,(R Z5035 u127 127),Z484,Z484⟩,⟨Z1393,(R Z5648 u117 117),Z1393,Z1393⟩,⟨(R Z2451 u127 127),Z7518,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3735⟩,⟨⟨(R u7 Z719 7),(R (R Z5204 u90 90) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6080,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z919,(R Z5342 u90 90),Z919,Z919⟩,⟨(R Z1972 u104 104),(R Z6432 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5378 u90 90) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u36 Z2041 36),(R (R Z6552 u28 28) u104 104),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z321 71),(R Z4936 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R Z5534 u93 93),Z1206,Z1206⟩,⟨(R (R Z2292 u76 76) u100 100),Z6955,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3505⟩,⟨⟨Z602,(R (R Z5081 u84 84) u90 90),Z602,Z602⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5788 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2509 57),Z7682,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨(R Z780 u12 12),Z5242,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1760 u100 100),Z6192,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2837,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4856 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5406 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z6688 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3320⟩,⟨⟨(R u7 Z341 7),Z4956,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5564 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2382 126),(R Z7136 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3579⟩,⟨⟨Z653,(R (R (R Z5111 u84 84) u93 93) u117 117),Z653,Z653⟩,⟨Z1579,(R Z5956 u68 68),Z1579,Z1579⟩,⟨(R u116 Z2598 116),(R Z7808 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3831⟩,⟨⟨(R u1 Z823 1),Z5296,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u52 52),(R Z6276 u104 104),(R (R u36 (R Z1842 u35 35) 36) u52 52),(R (R u36 (R Z1842 u35 35) 36) u52 52)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5430 u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,(R Z6802 u68 68),Z2187,Z2187⟩,Z3373⟩,⟨⟨(R u65 Z418 65),Z5002,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5623,Z1372,Z1372⟩,⟨Z2417,(R Z7444 u28 28),Z2417,Z2417⟩,Z3675⟩,⟨⟨Z696,(R (R Z5188 u84 84) u117 117),Z696,Z696⟩,⟨Z1649,(R Z6028 u68 68),Z1649,Z1649⟩,(R u99 Z2655 99),Z3881⟩,⟨⟨Z879,(R (R Z5326 u90 90) u127 127),Z879,Z879⟩,⟨Z1924,Z6360,Z1924,Z1924⟩,(R u121 Z2955 121),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨Z294,(R Z4911 u84 84),Z294,Z294⟩,⟨(R u71 Z1163 71),Z5492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,Z3441⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5048,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5710,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2459,Z7553,Z2459,Z2459⟩,Z3753⟩,⟨⟨(R u7 Z725 7),(R Z5208 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z6104,Z1712,Z1712⟩,(R Z2745 u61 61),(R Z4060 u90 90)⟩,⟨⟨Z940,(R Z5347 u90 90),Z940,Z940⟩,⟨(R Z1976 u104 104),(R Z6456 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3029 57),(R (R (R Z4784 u12 12) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31087 ok31087)
