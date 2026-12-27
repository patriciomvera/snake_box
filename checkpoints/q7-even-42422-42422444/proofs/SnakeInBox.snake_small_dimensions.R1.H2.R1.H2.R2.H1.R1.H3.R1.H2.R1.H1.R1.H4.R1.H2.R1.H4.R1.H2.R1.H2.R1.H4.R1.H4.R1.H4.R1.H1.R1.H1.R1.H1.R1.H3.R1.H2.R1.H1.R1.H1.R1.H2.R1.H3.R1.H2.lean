import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s43682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 7969885257028256448574) (lf 57349)) (node (lf 35736342732825) (lf 963886874261880856) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 5682272796012252938260) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9740061023700435124228) (lf 105562176487448) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035927981531652230) (lf 11543085096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104516) (lf 134702523580428) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957436039342) (lf 999880487445594132) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5436219409) (lf 14362001419) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 7969669054559328321544) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449862207) (lf 7453205266386399789082) (lf 7449862207) (lf 7449862207))) (node (node (lf 48930482233365) (lf 123152416636939) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 14227947604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 7010429357724455305228) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 999889283538616356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335429) (lf 3424615) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1035951066443415576) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 8486511196778003169364) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720846502) (lf 7969687075554907602964) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 10470088732) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736874783047434250) (lf 16643981352) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465227) (lf 1103472079396962336) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 720658409120333846) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 16107044875) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 9150503889449974857772) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 7305649318299359805448) (lf 122610110881991) (lf 122610110881991)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1008892084880637976) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752076954) (lf 125359358771296) (lf 12752076954) (lf 12752076954)) (node (lf 6510338079) (lf 6272586616372495335436) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 8191246172719034187814) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 100066027552796) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 9150593984532266614870) (lf 15503777987) (lf 15503777987)) (node (lf 1621357445350457384) (lf 7305649324896429572116) (lf 1621357445350457384) (lf 1621357445350457384))) (node (node (lf 385041) (lf 116557292929064) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 1008918473160097832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998051014) (lf 16443179088) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1108019663920054450) (lf 7453277321781414592534) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954848892909928580) (lf 105562176700480) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 828759097586614280) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 7453376406470775062560) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 11543085080) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372703) (lf 963870381855916086) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 828752500785184780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 7969849220534656024624) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 125355869642884) (lf 9150449837458353291292) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 1035953265735155812) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 882806691967041556) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 11543830572) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 1117010363385823272) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 6051198663690790535176) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 7453367393773962166294) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985488019) (lf 1117009265149542484) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 131954281152576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691900407449987481624) (lf 8191246156226359771144) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522841) (lf 8781397866791225835556) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 16643981336) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 8412679173491640680512) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806307) (lf 909828289194442764) (lf 6778806307) (lf 6778806307)) (node (lf 3391829) (lf 107764488208452) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3244383) (lf 909835981749305414) (lf 548869)) (node (lf 53328528744465) (lf 1080980466318344216) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 1117004865827848268) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7449927719) (lf 6493929535256949604372) (lf 7449927719) (lf 7449927719))) (node (node (lf 79174032212100) (lf 117656804573208) (lf 79174032212100) (lf 79174032212100)) (node (lf 2751782949) (lf 1116987273641295912) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871749) (lf 1103503963892465676) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211025) (lf 5903651740395191353366) (lf 7584211025) (lf 7584211025))) (node (node (lf 10805715081) (lf 1138778) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622121) (lf 11543461932) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 6051252706886319079432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210014103650366) (lf 828753601236353050) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10330573015638421454856) (lf 1080989262411497483) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12886417590) (lf 123159664394326) (lf 12886417590) (lf 12886417590)) (node (lf 15101304989) (lf 666609716033650700) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 7305703377987562766374) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 136347495776280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 8855464092651374805076) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 828750302298767380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 1026906486276390940) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 963870381587218472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1103473179177041956) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 6493992586751244533782) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 8855392013067104190508) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 8781388844198808289288) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 7969786161343779700768) (lf 3227913) (lf 3227913))) (node (node (lf 2214830101) (lf 1116978477548142616) (lf 2214830101) (lf 2214830101)) (node (lf 532509) (lf 136354475212896) (lf 532509) (lf 532509)) (node (lf 123710025162959) (lf 7305604284502109274124) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 999890383050244134) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 117658213859356) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 9150666042126304673878) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 8191093040436098662420) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647199) (lf 123151745089543) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 963886874261880872) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750395921) (lf 134703328395332) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 855785094336987158) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 1035933476472012864) (lf 116558702747780) (lf 116558702747780)) (node (lf 1499315) (lf 126456051843126) (lf 1499315) (lf 1499315)) (node (lf 66526426882133) (lf 7969786148149640167432) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 7969903254934091546656) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 1116987273641295896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 9150548930943806783542) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 7010528436916257636364) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 8191246178216592326704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 117656804573195) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 8265096193911231774748) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 1117019159479009382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856897071) (lf 972878684514615316) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1026943867054456872) (lf 4228243495) (lf 4228243495)) (node (lf 963886882651390098) (lf 7010429355525432049672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2039929) (lf 8191246163922941165590) (lf 2039929) (lf 2039929))) (node (node (lf 819742003734659206) (lf 1026938371845161046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 13690945612) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 972852292208951304) (lf 15101272279) (lf 15101272279)) (node (lf 3277083) (lf 7969786163542802956324) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 954868679756480536) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1080969471202115648) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7453340366678639755276) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 999907981276201030) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 8191327255104513048646) (lf 548875)) (node (lf 87046201075363972919820304) (lf 1026938369496236056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295802051) (lf 8486466160781729382484) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 7969669061156398088212) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 352267) (lf 125353386082328) (lf 352267) (lf 352267)) (node (lf 26940786647049) (lf 14227767336) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 134702523645972) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792661942320) (lf 693636811356061718) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1204243) (lf 15301927012) (lf 1204243) (lf 1204243)) (node (lf 26941055115281) (lf 11543593004) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 7305631303900850290696) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 101165405175834) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033136959498) (lf 1117019160485757030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136352328261814) (lf 131955757547606) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008927826794610844) (lf 6493929530858903093260) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522861) (lf 882806693175001126) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 864776894657396764) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 1026938369496268886) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098343) (lf 7969714097152671875092) (lf 8121098343) (lf 8121098343))) (node (node (lf 95118293049477) (lf 1105960) (lf 95118293049477) (lf 95118293049477)) (node (lf 3020251173) (lf 963875879145439272) (lf 3020251173) (lf 3020251173)) (node (lf 7449731143) (lf 1103500666968145956) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8781388851895389683734) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 100064618561590) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1116987273641672748) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178765) (lf 909828290536620064) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397517) (lf 116553870016536) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592311) (lf 15435907174) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 8191048000041778364428) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178821) (lf 828759099868315690) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 126454307012636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253833) (lf 1080987063388209242) (lf 14564253833) (lf 14564253833)) (node (lf 1630361895557480490) (lf 8191102047635353419796) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 1035944469373550632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078771728) (lf 7231754255613330292744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974951) (lf 101165136740374) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 112156226453515) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466515) (lf 112163071557696) (lf 1466515) (lf 1466515)) (node (lf 66526426882073) (lf 891813890416492552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326229) (lf 8191327234213792120864) (lf 3326229) (lf 3326229))) (node (node (lf 2214846487) (lf 14227767320) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1080963973643976758) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961569) (lf 8781415867995595816972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490125) (lf 8191327243009885143088) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 2684551179) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 1080949679992815644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113263389532298) (lf 1103464381204840456) (lf 113263389532298) (lf 113263389532298)) (node (lf 7449960495) (lf 7969876226739257507860) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214731789) (lf 13690830855) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1035953265466703912) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 8191020976244990836744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905708437688) (lf 972859988790345750) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7896026205551422750854) (lf 117654858416139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 13691076684) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 5534689831825006821388) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211553) (lf 882806693040783396) (lf 3211553) (lf 3211553))) (node (node (lf 12819095703) (lf 1080969471201902616) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 8781541968785162420236) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 999910180299456586) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 999917870841004112) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 7114276888) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295867589) (lf 1035944469373599828) (lf 14295867589) (lf 14295867589)) (node (lf 135805726941351) (lf 828747003763834900) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1400971) (lf 126453166161944) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 15301640232) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1103472078725873686) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507124990128) (lf 828750302432985110) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3422740499) (lf 1106026) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446953) (lf 8855256905078282829868) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511432038939215151174) (lf 6125057697579801018376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 6493992592248802672672) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 85764591550488) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 15435874394) (lf 12819194011) (lf 12819194011)) (node (lf 6510338139) (lf 7453160222693544607756) (lf 6510338139) (lf 6510338139)) (node (lf 3309873) (lf 972878685722574886) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1035913683047612444) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 1117010363385856086) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7584129065) (lf 6272631656766815633428) (lf 7584129065) (lf 7584129065))) (node (node (lf 7526974222789667537028) (lf 100059182333963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068262641749675245580) (lf 1035933474257109032) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714443) (lf 134702926594110) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8191102048734865047574) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 1080963973643681803) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 9150666019036560490540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 8191102041038283653128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 8191210140623480274976) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230797) (lf 125351036780568) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575607) (lf 16643981418) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 891813893100847152) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642914) (lf 7896071240443822080028) (lf 125355869642914) (lf 125355869642914)) (node (lf 13289160840) (lf 8486529217773582450784) (lf 13289160840) (lf 13289160840)) (node (lf 15906676941) (lf 828759098391920660) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302667) (lf 131950724382760) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 117653784674344) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 7969624018563054534664) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7453340372176197894166) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 1026937272333533268) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 1071957875511640072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 15301640216) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 7896161332227578953792) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709958062240) (lf 7969786150348663422988) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260753) (lf 104465953325118) (lf 3260753) (lf 3260753)))) (node (node (node (lf 22541666164741) (lf 196619) (lf 22541666164741) (lf 22541666164741)) (node (lf 127005875364007) (lf 8855446047466539712540) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1103463281961631756) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058031) (lf 909808493958610964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473609) (lf 14228185172) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1117019159478976552) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 6493929528659879837704) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007277) (lf 6272613645666841002010) (lf 2007277) (lf 2007277))) (node (node (lf 18143619768329) (lf 9060565082) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 14227816532) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 999900283352629284) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 1026932871938015256) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 954875277229064268) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 8781559983183671934988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227993) (lf 999917876880851032) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 972881979022901310) (lf 90117)) (node (lf 53328528777241) (lf 1008922871206674456) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 1117004865827717196) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820014244) (lf 5903633724897170210836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9740061028098481635332) (lf 105557411430411) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 864785690750451752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 1103489670241091596) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317645164718) (lf 1071938082557263892) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9731940489) (lf 14362435670) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 112161729380396) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406084) (lf 8191029983444245594120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 210014640652382) (lf 720660608143589402) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945329673) (lf 1080987063388209163) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 7231790286609372577804) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 8191327236412815376420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 864779649745649808) (lf 1080987063388209176) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 8855446078252865290324) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 6051252713483388846100) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 864791188308672552) (lf 11745468587) (lf 11745468587)) (node (lf 5436465223) (lf 134702523744288) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7969714098252183502870) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 16107266160) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491159056) (lf 7896161321232462676012) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804653084887) (lf 738665111048454152) (lf 135804653084887) (lf 135804653084887)) (node (lf 3383707) (lf 8191102054232423186464) (lf 3383707) (lf 3383707))) (node (node (lf 1946378261) (lf 1026906483658555416) (lf 1946378261) (lf 1946378261)) (node (lf 11946770586) (lf 126458870415456) (lf 11946770586) (lf 11946770586)) (node (lf 6376087639) (lf 6493947545257412608012) (lf 6376087639) (lf 6376087639)) (node (lf 3244351) (lf 7969903258232626429990) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 8486529212276024311894) (lf 14430101703) (lf 14430101703)) (node (lf 1621361844068073512) (lf 7453223277486374420500) (lf 1621361844068073512) (lf 1621361844068073512))) (node (node (lf 647185) (lf 116557561364520) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 1026932871938015272) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 134704671424600) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 792716003158392854) (lf 2040053) (lf 2040053))) (node (node (lf 116558702747794) (lf 105559156588555) (lf 116558702747794) (lf 116558702747794)) (node (lf 3691405347) (lf 12214550582) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 7010555456314998652936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 891800692518862880) (lf 3260687) (lf 3260687))) (node (node (lf 720662262378037388) (lf 954857684640038936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 8412679167994082541622) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 6494001588452941152268) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 8191210149419573297200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 13221798021) (lf 13221798021)) (node (lf 56627600613411) (lf 8265060165114212745244) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979623499) (lf 8855473108646722584676) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 891813891221798932) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 11543085067) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 125351037190184) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 882787995705966614) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171532435) (lf 117656804606038) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 8781541966586139164680) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162395) (lf 828759099465662500) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 954863182198259736) (lf 10805829787) (lf 10805829787)) (node (lf 106115221553312) (lf 963875880487796800) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 101164465651724) (lf 7181492323) (lf 7181492323)) (node (lf 3424597) (lf 999906881764573252) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3277151) (lf 7969903275824812474438) (lf 155655)) (node (lf 53330676293657) (lf 1117009263874179096) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 963886874530332756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 828744804740546580) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 9060433944) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 12214255656) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 1103512759985618956) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 6493947550754970746902) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 62125695688745) (lf 123156845821996) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 6125039683181291503624) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 7453250302382673575962) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1080989264223535204) (lf 1269787) (lf 1269787)) (node (lf 136352328261814) (lf 125358687682646) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832804045) (lf 7969660049559096819724) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 1117024657037197336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584145509) (lf 7305631310497920057364) (lf 7584145509) (lf 7584145509))) (node (node (lf 95118293082253) (lf 1035913685531148316) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1008906378532012072) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 828752501456273430) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 963864885371519020) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 6272640657369000624136) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 855785095008075808) (lf 3260681) (lf 3260681))) (node (node (lf 2214830093) (lf 327704) (lf 2214830093) (lf 2214830093)) (node (lf 368669) (lf 15301689444) (lf 368669) (lf 368669)) (node (lf 123710025162911) (lf 7453178237092054122508) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506497) (lf 8191327237512327004198) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 10469720092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 1026943867054456922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 6494001592850987663380) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 647215) (lf 123154362794024) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 116554273030184) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 5460866824533992112136) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991351) (lf 882806692101259286) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 1080969472745799744) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 12214681654) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 8191147077034557440008) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195157) (lf 8191264183819008819232) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489035404) (lf 12214255640) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592289) (lf 1026920777310224438) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212121) (lf 7453250294686092181516) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342667) (lf 7969903263730184568880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 136348502523915) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 963856088204754972) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 9150666050922397696102) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960551) (lf 999900282278887444) (lf 7449960551) (lf 7449960551))) (node (node (lf 7600842271574581133446) (lf 12885426183) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1035951066443415592) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 7305577260705321746440) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 909809593470238742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 963857191810515078) (lf 1035945571099918422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 999873890375827464) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293467) (lf 8191147092427720228900) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 963875879145439256) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8412724209487914467392) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 7969849200743446724620) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 1071965575314260038) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 8781623065464292442182) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1080981565829988376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543875) (lf 8855401042256591503444) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 8191029990041315360788) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 125351036649483) (lf 614411) (lf 614411)) (node (lf 3288670245) (lf 14362001448) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 1103489670777962516) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 7969687076654419230742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 15301640203) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 131952938975276) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 720650712538939400) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 972878684917268506) (lf 3252619) (lf 3252619))) (node (node (lf 10671595675) (lf 1117019160754192486) (lf 10671595675) (lf 10671595675)) (node (lf 16644571321) (lf 136353804124246) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 828744804203675660) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 891813892429758502) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 12027664488512300269574) (lf 1035945568885227606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584145449) (lf 8191075026037589147668) (lf 7584145449) (lf 7584145449))) (node (node (lf 112710479093893) (lf 327691) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 105559156588584) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 6494001593950499291158) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1008906378532012043) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 8486511174787770613804) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976533143) (lf 7453232278088559411208) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 101165807829024) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682651) (lf 117653515862040) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228309039) (lf 131956831289446) (lf 4228309039) (lf 4228309039)) (node (lf 123160269275294) (lf 8781343810401557757964) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195205) (lf 7969786166841337839658) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 10469851164) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 1117015860944044122) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 6494019607249497178132) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 126453166161960) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 116555346772008) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078755344) (lf 7305541231908302716936) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 974935) (lf 972878684648833046) (lf 974935) (lf 974935))) (node (node (lf 47832447000599) (lf 112157300195339) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 101164197216264) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162391) (lf 8781623044573571514400) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 14362001432) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 8412724203990356328502) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 828759097855049740) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178833) (lf 8781623053369664536624) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 9328459800) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 1116978477548650524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163810721930) (lf 1103469878763061256) (lf 112163810721930) (lf 112163810721930)) (node (lf 7449927727) (lf 7453376399873705295892) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 13691314252) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1080989262411497512) (lf 12819243183) (lf 12819243183)) (node (lf 12544182333624451366932) (lf 5903633718300100444168) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1121531563521802424) (lf 999881586957221910) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143619768341) (lf 1080981565829988363) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 131955086458956) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 5682263784414951669772) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 891813892295540772) (lf 3244321) (lf 3244321))) (node (node (lf 14966579351) (lf 1116998268757737496) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 8486529200181396406336) (lf 15235326147) (lf 15235326147)) (node (lf 6778560549) (lf 909804095912099852) (lf 6778560549) (lf 6778560549)) (node (lf 3539287) (lf 118759604551760) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1071975465952673872) (lf 1106053)) (node (lf 106113677893777) (lf 131948912263192) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369609413) (lf 116555346821204) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 7305604288900155785236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1663115) (lf 9060565016) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 15435874344) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062970472097464460) (lf 1103473178237517846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175186096) (lf 7010483406417541988374) (lf 16175186096) (lf 16175186096))) (node (node (lf 5570224147) (lf 868363) (lf 5570224147) (lf 5570224147)) (node (lf 62125695639569) (lf 8855301941074556616748) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 6493992579054663139336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 7969732118148251156512) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236565) (lf 10469212184) (lf 18143888236565) (lf 18143888236565)) (node (lf 12013887643) (lf 868442) (lf 12013887643) (lf 12013887643)) (node (lf 53332690034719) (lf 675616915288408076) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326257) (lf 999900283486847014) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 1116978477548240924) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 8412724221582542372950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8120999977) (lf 6493992585651732906004) (lf 8120999977) (lf 8120999977))) (node (node (lf 7527046280383705464964) (lf 100064886702120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1116998268757737512) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7969759134248457289750) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 1116992772206690358) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8191327264458147414166) (lf 8781397851398063046664) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 882793493264105504) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 126450682626072) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 136355548954736) (lf 12953575599) (lf 12953575599)) (node (lf 53332690018385) (lf 7453205258689818394636) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162439) (lf 101166881570864) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 1026915284114751620) (lf 8412580074508629049372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 118760544960648) (lf 8855473106447699329120) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906676909) (lf 7305703368091958116372) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 136348502523944) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1008923970718318632) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 8190984947447971807240) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 855766397941694486) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546404981246148614) (lf 1026937272601968724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437260579116744491030) (lf 125357211287616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210438565912) (lf 7453367386077380771848) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293463) (lf 747687703466000420) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 15435874328) (lf 6375596059) (lf 6375596059)) (node (lf 869299194036617376) (lf 954868681233039424) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709823844512) (lf 8191147079233580695564) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293521) (lf 972881985465417790) (lf 3293521) (lf 3293521)))) (node (node (node (lf 22541666230281) (lf 1138712) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 1103469879031496716) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235982) (lf 7969903248337021779988) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957257) (lf 14227767307) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 136347495776296) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 828744803935240200) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007261) (lf 828750302701420570) (lf 2007261) (lf 2007261))) (node (node (lf 48930482233367) (lf 7114276875) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 123159530176596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 6272559594774731063308) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7969885242734605287460) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793629) (lf 1035940071326973976) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 9150539935839179931724) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 972854491232206860) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277145) (lf 1071975470918910040) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 999906875724660804) (lf 155653)) (node (lf 53328528777233) (lf 1026937269984591896) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 6051207677487115059220) (lf 1892455) (lf 1892455))) (node (node (lf 9740061028098951421958) (lf 112159246352408) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 1103492968776024076) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407076245678) (lf 8191327227616722354196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10805715085) (lf 1106010) (lf 10805715085) (lf 10805715085)) (node (lf 26941189365801) (lf 116559775957036) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002018649834406036) (lf 6493947543058389352456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014640652350) (lf 7969714100451206758426) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 48930482233353) (lf 1117015860944044039) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 136353669906516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 7305577262904345001996) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 828755801064947750) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 1008894837821505680) (lf 1117015860944044056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 6125039689778361270292) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 10470121500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611234467) (lf 918834384642424872) (lf 11611234467) (lf 11611234467)) (node (lf 6376005711) (lf 1103489671583268896) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 8191075027137100775446) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 16643981319) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645356941328) (lf 8412670155297269645356) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122610110881943) (lf 7969732104954111623176) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 828759099197227040) (lf 3178761) (lf 3178761))) (node (node (lf 1946378253) (lf 1035913683047514136) (lf 1946378253) (lf 1946378253)) (node (lf 104465551409306) (lf 15033253984) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376087631) (lf 828747003226963980) (lf 6376087631) (lf 6376087631)) (node (lf 3277119) (lf 8191264187117543702566) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 9150621006130030886998) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 738671708118220820) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 117656804573224) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 112157300195368) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 134705074077790) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007269) (lf 7969786155846221561878) (lf 2007269) (lf 2007269))) (node (node (lf 116558232961156) (lf 1008911876090232843) (lf 116558232961156) (lf 116558232961156)) (node (lf 3691405331) (lf 123157516910646) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 7305703361494888349704) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 8781541979780278698016) (lf 3293455) (lf 3293455))) (node (node (lf 990879889489084564) (lf 963864884028997656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292319) (lf 8486466144289054965814) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 828753600296828940) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 891809488611885104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 7896161312436369653788) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 9150621013826612281444) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 909828289731313684) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 126450683035688) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 6493920521460625080328) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7969876227838769135638) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 1008923970718318599) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 116561923440716) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 909801896888844296) (lf 14564384981) (lf 14564384981)) (node (lf 3195163) (lf 7010555471708161441828) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 1026920777309929496) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 9150548936441364922432) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 972878683977744396) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 108863999836230) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 8191264204709729747014) (lf 155659)) (node (lf 87045020344130017658339344) (lf 117653784674328) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940565911115702276) (lf 8265105231896812109908) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61029808136231) (lf 7010438369321756573716) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 123151744958471) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 12885426216) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1103464382010146836) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129856716849) (lf 828747003898052630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879587985) (lf 15033171979) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446959) (lf 125355869110316) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 6493974564656153624584) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 7969786158045244817434) (lf 3187075) (lf 3187075))) (node (node (lf 10404098780955983101962) (lf 1117018061242564708) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136352328261814) (lf 126458199326806) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 8191020978444014092300) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 8191147093527231856678) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3441003) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062800) (lf 774704900767809564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 9150621005030519259220) (lf 1630279) (lf 1630279)) (node (lf 8121016421) (lf 7453205263087864905748) (lf 8121016421) (lf 8121016421))) (node (node (lf 112710479126669) (lf 94567328481320) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 1026920777309929512) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103490771363348516) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 7969732112650693017622) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 954863185621057590) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 8855401020266358947884) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631447) (lf 6494001586253917896712) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 882806692772347936) (lf 3293449) (lf 3293449))) (node (node (lf 1946329101) (lf 100059182333976) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 693631313797922828) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522881) (lf 8781623047872106397734) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1035951066443415642) (lf 14564253893) (lf 14564253893)) (node (lf 1630363545429098538) (lf 828753600833699860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81605370723245044590002182) (lf 123154631229480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 1008922871206674472) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220432) (lf 6124949611188743929864) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147479) (lf 891813891356016662) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830433718291) (lf 1080969471201902603) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 131953610063926) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 8781442887394336833544) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 972865486348484640) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 12885426200) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1035927976699183158) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 765688907835981836) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375437) (lf 972874282441506864) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 85770966892568) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8855401011470265925660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 1117024657037197418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076833839) (lf 7453367392674450538516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 12886007872) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 123152416636968) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 666607517010395144) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7969903249436533407766) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870385950048390) (lf 1035945571368353878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669479) (lf 125358016593996) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 8191327221019652587528) (lf 16711885015) (lf 16711885015)) (node (lf 3326235) (lf 8781442902787499622436) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 1026926274868150296) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 8486511185782886891584) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 7453376395475658784780) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 111063023091786) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 8781650087062056714310) (lf 548883)) (node (lf 106113677910173) (lf 1117010363385823256) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 6051225691885624573972) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 125353654517784) (lf 1155211) (lf 1155211)) (node (lf 2751766537) (lf 737320) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097464516) (lf 134700107169812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175186156) (lf 6051252714582900473878) (lf 16175186156) (lf 16175186156))) (node (node (lf 1812111379) (lf 15301959780) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 7969714090555602108424) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 8191327230915257237530) (lf 3260675) (lf 3260675))) (node (node (lf 10537361555) (lf 131948912394251) (lf 10537361555) (lf 10537361555)) (node (lf 12819259563) (lf 15033172058) (lf 12819259563) (lf 12819259563)) (node (lf 53332690034775) (lf 7010438364923710062604) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211569) (lf 909828290939273254) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 1008892084880736284) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106338197510) (lf 117654858448982) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121016361) (lf 8781370836397368541204) (lf 8121016361) (lf 8121016361))) (node (node (lf 112711552966797) (lf 1138728) (lf 112711552966797) (lf 112711552966797)) (node (lf 3020251149) (lf 1008911876090232872) (lf 3020251149) (lf 3020251149)) (node (lf 13893198023) (lf 1103503965637296166) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 1035927978913873974) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804653068439) (lf 747672310303211528) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 972878685319921696) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 6040125464) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309023) (lf 136354877866086) (lf 4228309023) (lf 4228309023)) (node (lf 1008928926440472734) (lf 6272613637970259607564) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 909828291207708714) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 131951865233436) (lf 125905692565637) (lf 125905692565637)) (node (lf 14497136836) (lf 1035953265466703962) (lf 14497136836) (lf 14497136836)) (node (lf 16175177933) (lf 765693305882492948) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 131948911853575) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 1080980466318344232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 7453115184498247565320) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 999900282413105174) (lf 974903) (lf 974903))) (node (node (lf 47832446984211) (lf 1080976068271767563) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680295) (lf 117660629778496) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332377) (lf 972878683709308936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211543) (lf 6494001601647080685604) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 737304) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389089) (lf 8486511180285328752694) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 7305703363693911605260) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211601) (lf 891817192172601406) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 196615) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 8412724189696705167388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 1103472077786349576) (lf 113263322349706) (lf 113263322349706)) (node (lf 110620845065368920025317422) (lf 891794095449096212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 13690830859) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 1531270608053633044) (lf 6051207670890045292552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1121531563521802424) (lf 8191327228716233981974) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 136353133035596) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 5903624713299868942348) (lf 16711950553) (lf 16711950553)) (node (lf 3277089) (lf 101166076264484) (lf 3277089) (lf 3277089))) (node (node (lf 14966841503) (lf 112156226453528) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1026926275271098432) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7969903243938975268876) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 122058139484240) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 8781650096957661364312) (lf 1138821)) (node (lf 123705863938193) (lf 136347495645208) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674949) (lf 1080980466318393428) (lf 15369674949) (lf 15369674949)) (node (lf 135805189808295) (lf 7453178241490100633620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 131950455947288) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 868392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097415308) (lf 134702523662358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175169712) (lf 7305631311597431685142) (lf 16175169712) (lf 16175169712))) (node (node (lf 3422773267) (lf 1138794) (lf 3422773267) (lf 3422773267)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 828752500516749320) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 8191093047033168429088) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 954848888546885656) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752142506) (lf 16107044954) (lf 12752142506) (lf 12752142506)) (node (lf 53332690001999) (lf 7969669056758351577100) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277107) (lf 1071957877524906022) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 94568469331996) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 8486511197877514797142) (lf 13893165251) (lf 13893165251)) (node (lf 8121098281) (lf 828752501322055700) (lf 8121098281) (lf 8121098281))) (node (node (lf 7527046286980976582794) (lf 105562176487464) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 954868683179196480) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080969475564880016) (lf 112162400469046) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061571222) (lf 7305676339897124077576) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 7969876233336327274528) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682645) (lf 131948911853592) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575583) (lf 8486421108292781178934) (lf 12953575583) (lf 12953575583)) (node (lf 53332690018337) (lf 720652911562194956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 972878686393663536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 125355399856260) (lf 8486367050803601473564) (lf 125355399856260) (lf 125355399856260)) (node (lf 14497136776) (lf 9150621011627589025888) (lf 14497136776) (lf 14497136776)) (node (lf 15906480301) (lf 7969786154746709934100) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 136348770959400) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 1026938369496236072) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 5534689829625983565832) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7969849206241004863510) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279848181766) (lf 1035944471588290644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578662) (lf 126456722931776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900403601495457816) (lf 882780299124572168) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3326231) (lf 7969741127546529169444) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 868376) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 8855392024062220468288) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 8781442889593360089100) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 999903583229689918) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79790579942186610048679940) (lf 100064618266648) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 8486529180390187106332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1103472078054785036) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436235950) (lf 8191264177221939052564) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288604689) (lf 14228217940) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 1117024657037197352) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237781) (lf 7305586267904576503816) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 7010483408616565243930) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346057) (lf 131948912263179) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 125358553464916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 6493920523659648335884) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 8191246171619522560036) (lf 3211559) (lf 3211559))) (node (node (lf 53328528793625) (lf 1080976068271767576) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 963882476483821644) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 1071933684510752780) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342681) (lf 1071978769453793374) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 8191327254005001420868) (lf 286725)) (node (lf 53330676293661) (lf 1035944469373550616) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 8486529206778466173004) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927751) (lf 6124994653782087483412) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731907717) (lf 116557292929048) (lf 9731907717) (lf 9731907717)) (node (lf 22542605918217) (lf 1080958476085461032) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849541) (lf 134699570298892) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 8781650059574266019860) (lf 1974385) (lf 1974385))) (node (node (lf 11879456909) (lf 737291) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 9002984002601856041108) (lf 7305604282303086018568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 210014640521278) (lf 8191075029336124031002) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10330573015638421454868) (lf 1117015860944044043) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136902151184567) (lf 14362034262) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 7453151215494289850380) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 1035953265466703896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 8486529211176512684116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 6272613642368306118676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 963856091224653852) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 954863182198259752) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 134700912476192) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 16644104312) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 954857686116761644) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415303) (lf 8191093033839028895752) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 7305703374689027883040) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 1080949679992307736) (lf 18143888187405) (lf 18143888187405)) (node (lf 532525) (lf 131956428636256) (lf 532525) (lf 532525)) (node (lf 105784551419033653416149022) (lf 7010456379322219577356) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 972868784883367974) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 1117010363385987158) (lf 15503909063) (lf 15503909063)) (node (lf 61030076604459) (lf 7969732111551181389844) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385055) (lf 117657073008680) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1117004865827602472) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 134706147819630) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007253) (lf 8191147084731138834454) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 1026926277217255488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1378131176212152338) (lf 125356540198966) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 53332287348821) (lf 792708306576998408) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 909815091028377632) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 1080958476085461016) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864796144030826654) (lf 8855401025763917086774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457250336) (lf 8191102043237306908684) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162443) (lf 7969885249331675054128) (lf 3162443) (lf 3162443)))) (node (node (node (lf 73735) (lf 105562176487435) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 954848888949997596) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 9150666049822886068324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211047) (lf 101165002522644) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 136347495645224) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 828743704423596040) (lf 14430134419) (lf 14430134419)) (node (lf 1117028512710705334) (lf 7969885235038023893014) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 118209782210711) (lf 1008923973335646294) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 117661435084876) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 7969903241739952013320) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 1035927976698888216) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1026926274868363328) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 999900281742016524) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 972886383511928902) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 8781560015069509140550) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1008923970718318616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931139) (lf 8412679184486756958292) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 675621313334919188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 221195) (lf 123154362794008) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 13690830888) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 1103472078591655956) (lf 130305886871693) (lf 130305886871693)) (node (lf 7583965233) (lf 7010456384819777716246) (lf 7583965233) (lf 7583965233))) (node (node (lf 792721505079361672) (lf 15033524320) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 35737416605737) (lf 126455380754476) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 828750301493461000) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 882806692369694746) (lf 3195139) (lf 3195139))) (node (node (lf 85232590831888008332066826) (lf 126453166194790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 14362165334) (lf 16644513974) (lf 16644513974)) (node (lf 14832738461) (lf 8781316788803793485836) (lf 14832738461) (lf 14832738461)) (node (lf 3326251) (lf 855785095410728998) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 10469310492) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 9150666041026793046100) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913040425) (lf 720657309608706068) (lf 6913040425) (lf 6913040425))) (node (node (lf 112711552868493) (lf 327687) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 100062672109608) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 134701180911652) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 8191093041535610290198) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 963870384875814966) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 9150548925446248644652) (lf 132504104607917) (lf 132504104607917)) (node (lf 118211661586583) (lf 828753600028393480) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 891813892027105312) (lf 3326217) (lf 3326217))) (node (node (lf 88521223397525) (lf 105557411561496) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 136354743648356) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926440472734) (lf 7969687071156861091852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 8781650069469870669862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 55528357437477) (lf 125354795368476) (lf 55528357437477) (lf 55528357437477)) (node (lf 13356277897) (lf 123152416637018) (lf 13356277897) (lf 13356277897)) (node (lf 1630363545428901930) (lf 7969741118750436147220) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187979) (lf 125353654517800) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 1026937269984591912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298487312) (lf 6493884492663606050824) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 909828289865531414) (lf 8121147447) (lf 8121147447))) (node (node (lf 30238650343447) (lf 1116998269764829248) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 855785093397463048) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277077) (lf 999887084515360800) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 13690830872) (lf 2214846491) (lf 2214846491)) (node (lf 4362477601) (lf 100062672404534) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 8191120057635816423436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457357) (lf 999895880608383024) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 9060024344) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 9150548916650155622428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960527) (lf 882786896194338836) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140957193) (lf 12885426187) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1117015860944044072) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 7969660047360073564168) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437720) (lf 8191264178321450680342) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 963870386419851398) (lf 117656804737110) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802102669463) (lf 126457528238156) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 8781623031379431981064) (lf 15101272277) (lf 15101272277)) (node (lf 3178785) (lf 855785095276511268) (lf 3178785) (lf 3178785))) (node (node (lf 14966579355) (lf 1035933474257109016) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 8855446067257749012544) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 8191246158425383026700) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 972888582535184458) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3514795) (lf 999910174259544138) (lf 548899)) (node (lf 123705863954589) (lf 123151745499160) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 1008922871206723668) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 6272586620770541846548) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1269899) (lf 126452897726488) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 15033172008) (lf 3288670217) (lf 3288670217)) (node (lf 990904631520952460) (lf 1103469879702585366) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 6493974572352735019030) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 15435874315) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 7822239236948668891180) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 8191075019440519381000) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 6125057710773940551712) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 136348770959466) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819259547) (lf 15301640282) (lf 12819259547) (lf 12819259547)) (node (lf 53332690034767) (lf 7231799293808627335180) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244337) (lf 101166210482214) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1026906483658653724) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 1080981565830021206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121098341) (lf 6125057704176870785044) (lf 8121098341) (lf 8121098341))) (node (node (lf 6346382602072256233604) (lf 100064618266664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1026926274868150312) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 134702523826218) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 7969741119849947774998) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 1035927979182309430) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1080969475564880044) (lf 8486529189186280128556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804116066455) (lf 7969741112153366380552) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 999900283084193824) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230805) (lf 123151745089560) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893667069982) (lf 16107044970) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609909481630) (lf 828750301761896460) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260741) (lf 855785096081817648) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 94569074278532) (lf 136349911810076) (lf 94569074278532) (lf 94569074278532)) (node (lf 118760544960648) (lf 136347495776346) (lf 118760544960648) (lf 118760544960648)) (node (lf 16175177901) (lf 7969759133148945661972) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 131948911853579) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 1117009263874179112) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 630578719991365640) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7305766419586253045782) (lf 7986798647) (lf 7986798647))) (node (node (lf 84022336846697872777953286) (lf 963886877550231636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680279) (lf 12885639232) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865689) (lf 999900281473581064) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227927) (lf 828753601907441700) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 15033171992) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 918839884214009920) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958095008) (lf 7453277316283856453644) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244369) (lf 909831590682116158) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 1105944) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 8486511165991677591580) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 134702523547656) (lf 1679437) (lf 1679437)) (node (lf 132507192058063) (lf 8781541973183208931348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 13691347020) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1080990361923141672) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522401300) (lf 6124994647185017716744) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905573990584) (lf 8781623039076013375510) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945346069) (lf 126452897726554) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570708) (lf 6051198665889813790732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326241) (lf 972878685588357156) (lf 3326241) (lf 3326241))) (node (node (lf 8191210140627843104918) (lf 1008918473160097816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161600707) (lf 9150666030031676768320) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 8191264172823892541452) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211609) (lf 130854232637520) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 1026943867054456856) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295801989) (lf 8412724220483030745172) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720846534) (lf 693635711844433940) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42334217674757) (lf 136348502523928) (lf 42334217674757) (lf 42334217674757)) (node (lf 10994736874783114616842) (lf 16107044904) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1695823) (lf 134702523695130) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7453205264187376533526) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 918828889097732140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 7010501413119470108680) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 6494001599448057430048) (lf 3449251) (lf 3449251))) (node (node (lf 2214830107) (lf 963856087935844376) (lf 2214830107) (lf 2214830107)) (node (lf 12752142490) (lf 16643981402) (lf 12752142490) (lf 12752142490)) (node (lf 6510338135) (lf 8191029985643268849676) (lf 6510338135) (lf 6510338135)) (node (lf 3309875) (lf 7969849215037097885734) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8855211860285916020764) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 8855446079352376918102) (lf 14430036163) (lf 14430036163)) (node (lf 1621361844068073572) (lf 7231862348601457147924) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 253969) (lf 105562444922920) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 963882476215304232) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040845519) (lf 134703731900490) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 963875882433953856) (lf 85771907383428) (lf 85771907383428)) (node (lf 1080969475564863632) (lf 116560447045686) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076770979996205891734) (lf 7969759126551875895304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 8191237162221244547104) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 136347495235608) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372719) (lf 9150503894947532996662) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 7969714092754625363980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 8855301932278463594524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14497120392) (lf 9150666047623862812768) (lf 14497120392) (lf 14497120392)) (node (lf 1080994217999302828) (lf 8781442893991406600212) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302663) (lf 11543085063) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 1035945568885194792) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 5903624711100845686792) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 8191210135125922136086) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1117009264881107028) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 12885770304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900407449987498008) (lf 7453376393276635529224) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3490073) (lf 8191102056431446442020) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 16107044888) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272032) (lf 9150539929242110165056) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 105557411430407) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 9150666010240467468316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1103473177566429196) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 972858889278717972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 675614716265152520) (lf 119311307415701) (lf 119311307415701)) (node (lf 16376496348) (lf 7305631313796454940698) (lf 16376496348) (lf 16376496348))) (node (node (lf 18143619751945) (lf 136348770959450) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 126458065109076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 828743704692031500) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 8191264186018032074788) (lf 3227943) (lf 3227943))) (node (node (lf 18143888220177) (lf 1117004865827602456) (lf 18143888220177) (lf 18143888220177)) (node (lf 8338874188302428700867) (lf 8486466156383682871372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 8781650055176219508748) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 891817185193279550) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p43682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x145c25791a78e3a10e28b3c17922cd469639e80cca347033439e88550e4a0202130c26104dd210642c88410d5546863e984caa33f03dc8cec0670109466e0338287008201f28ccc7290f2d465e8728084a32b05e407b828b05ba43f28c9c06700fd4646033804300fd463e1e68322a31b16fc26850fd80ce44b4406878304da004c00390fca25b019c396875b2259448689082728f4b20d43d25105819a4414109518ba24a1d9a884c019019a4424387478d901a1e328c4c3d30725461e17a8684a30b01c40f9852502d545fe0ec808f22fd1ed642387b4a30708ec16947c58f521f128c0c1bb20e145fe1db818d0f4e20343b55137a26e03328bec23b04ad1cfe39f80cca2170334885818ca2f70f641c945b1819a13442d8873ca2f30bd434a5177807e019c07b819b00fe1d2e3a58136a2eb0f4c1c25115847244528b9c11f00e207c40b4517180ce03bc051807f22df1ca439a516d822e055a8b5c4dd0b2a15f286fc07321bd301e62a8463180d45a626c84ee8537024414d516780ce03dc0e8820d02ae45968928772a2c701bc02990d8a0ef01bc0299076a2c31f743d4873a8e731e344068738a2bf041c1638334a283025408382c722811c6638c87dc8e2f203438b515d85e209ea8adc0d301be449a866c4d90aae433286fc2f121bd456642f880190b220028abd1250f1545562e29087a10e1baa426c84f10991d163a280cca2a71fc440b88648fc321643f05151843e0f82871c6d30b3e1c1a598c10521c5216e42e885b218d1d2e3a588570e4d2cbe59885a3165d453e25f85b2a23b040c88e50ed80e207c4876478790aa1e1a8a6c8470efd452e3b98729908e1ca28a4c1790419451e03480cd2246057a8a2c7890f2a0c7a399c8570e65450e873831ea283016c05b5133812201ac11b9133053a44fe3be913d90ae1e22890d1210efd44ee10f83e2a27301ac89951378e7a2154398511d812a014405b477b80a2014c0e4471d8f8a1c66066871d0e8d1c363bd87830e1a1c6439287c322391efe3a080cc8e27033439e87410e1a1c4c39287bf223b44740405135908e1efa899c23704dd44c61f58517087527f623d89fca25f045c88f512d80fa00140ab512b81460c74894c7330f2b215c3ca512780a6022288fd11f019944964238756a2471d5c890c8470e81447e3a1906302ad1e6638c8798a23b002421a511b8cd62c3a871c0950376438a3a9c8550ea54466034804101ee05e488bc07d21cb03348728724a22b0bf4039836704f51da641a8768a1f343e43bd511383ae055a888c2fd0701443e42a877a8ecb215c3b247bb90aa1eea886c0cd22171d94884c8570e7d441e3b7820ea20b43943b7510381a60cd2880c103011143fe08f81688eb31d6441a8780a1fb055c03e90fb8ea643e642a8724a1ef1dc487ac8570e95417e04d905ea1e71c643c150f190be43be42c882aa1db0da40b442618f06033438c874484b309640108260a1d708dc13650e9863a439e066879321cb215439e50e380b202da870c07305fa437e11c827aa1bb01cc17e823904f9436e011803704ad43660848088a1af12ec2db50d58d96434e2a286eaa1a31b1c20c858b0a05433e12182450d81424e2c790928ddf1b0c2b986eea19b13c4390c7e70dd61c8442847238e46216a865c2030b894326056849ca18f1b2c38347238e46212437550c581d216d2861c6df0d860e1c37950c1a16a171285fc6cb0dd542f611f8038a1771b5438350b9901e171285bc5c3216b1f8442c8810a167136427850b189ae4242857c6dd0d8615b4377484390861aaa3f1c84f0fc51d7e390875ea15b1f7c3ffc85d0ffd42ae3ff885d109142a60868334a14f1b0c377471f843e176a1afc71f0f420d7a852c6ab1006213c42150a38a3242863ef87eb90ba1faa84fc39f07420d3c154509da12e1b0284dc3e121330ccc19580eaa12f00cc01a85eea12b092417d82a8a127086c05681c6a1231b642a7908f82a6146a846c6af2079422e17b82a8a113170c843c84d109e204a842c6c50bf61bf4281435d8daa0ec41ae508389ae13ba840c23d04760e8a83fc39f074641f604c823b05f20aa283ac4bb20e941ee299852b026141e6037907782160222236c3f508d941d62909052a0e7026c25a83f508e941c608f813ea0df04fc019825ca0db1dec42a8792a0d712ec0f985330b5d41a606b80e70449419e00480050002128c289843302b241963e09063906a1d62830c0dd01c600e211fc23d047e1b0282fc4b708e9417636e85aca0b701d437786db0dba112a82cc10903ca088a82bc6950d3a0bd482ac4bf01d5414e0f485ae8deb1b6c37a45c78b32171a828c109209f0794112504d8212412e0378088a093047c0a0422d8b0e1272113c22d01a6089a37bc5750ded411e32e86fea08b1b0c37b5043899641063dd85b190aa1f4a2a0c2f50d0511b604d84b508d914ee2a086b70a7516b62d880e70b5940fe36785590dd540f62c786fea077118c32750398d6240de32e90358b0e1bfa819c4630b0140c630d9020a05f1c14816c8492057217442d50298d9a15443755027825e065a812c6bb0d6e189430f82ff04f5304e6098c230a9230fa609c54d0aa6304a5eec6cf0dd52ca65ee83a716512c6e1d483ab163528fe52f83a7147d408e27084e30071408612082f70505407e2ca84dd0af5) (q (ReplayFast.packedGroup 6 0x441a93ac2f5066947de03891f6a4e70b9c3df5271894e1f1a937c6550dfd49b60ec818ca4d70f1c934c3490745499e19e92658cae0b52931c3bd01d541560fa9054a4c3159426f90d0a4bf1704265525d87ce10ca92dc50d02d549663998770a4af09bc92ac017086948ee25f923aa4a70b74304868b0ce941561809054a4a31d3409b524f88fe0292926c58b0a09492e2e0820ea49305648318714a48f1f1c3a387250f8a0204922c0090865490e36186fea48316f4288820f22ca056291fc51702bd48f63e39106a4770c04341523989da04e291bd08104ad48d63a78714a4670fb422552318a1a1814225522f859a1bfa916c729010148ae02a904aa4530d4c1c452278c1648961f38434a4470f541c45221897a03aa8a2c2db228a0a7290fc301078d423620d8659211a17ea904c75322250fce0df86fe87e30fcc1f886c0a3f7016c16684930175478e0ed87c6a37f01f487d9112a377014c82551b9902a170a8dac2dd050a46928d8c1450b1a071a8d2c0f3008e0adc8955195870605aa8c7c17922250e0e372837c86f70dec35c83828e8301cc3a0518d83c24822042c067010944ae046912aa2ef02348f1426180d60982890c06b224145c608091e08e3b12a438e513385ba46e2386c06d0e1944660e89118a26303ec2655127894a4632837c2df231d416e17491be963712ac8984a3f822a45da42ec08d22e1215e361905a90ab017c837484f83a247ea423c1d1236121160e891949087128c8da483f811a46ea41ec2e3226520e602f82568def1b0c37b408180ce020203ec06700f9020e0338082831b023c0c6426d80d609b2053c08d014d0a76048829c831f023c0c74191811e064221bc06d086d10d60368434814702340514469812611a2219c06d086510ee036843a887301b421c427180d609c213ac06b04e909be035826e84e701ac139415f80d2057a0acc06902b1056e034815a82bb01a40ae415780d2055a233c09308cd029604680a4815302340544837898e1202150c09105410a7e048829e906b2c6c51f482f80e2449a410c84f1085206e42788208fdf213c3f747a1909e1e8240bc84f10351c4642387108ff3211c3fc4779908e1de23a6c8470e991f1e42a91a48e17215438547af90aa1f1a3d6c7af0f591e463d787908ec31ebc3b04815902e2052403c817100d1fc640b87f08fcf205c3f347d1902e1f42414c83d105d1f3e41e87ce903b20f440e479d90ba1e72413c85d10511ea63d48838901b1ea441347fd8f521ff23eec7a90fb91ee63d487b88e37203438d4825901a20da405c80d10490d1e41a83468ff720d440547b3906a1fea3bac8350ee91c3e42b870e8f3f215c3d946ab908a1aaa3cec83f0d550d1e3ce83468e371e7c1a340198e36006238ac71500311c4638880188e1f1c3c00c470b8e16006290ec1d905ca0eda8e8c06b23a1444e08b8069222548460e79210a2bb01cc8ae521b8db61bba84ac0992129422e04c908aa0eb173c83a46f58d861bd205dc095017517f636285fca06301cc818427b80e609ea237c09b08dd11ce04d8472850701cc141427f80e609fa13ec07304f90a0603982808553026415445058d8e14120b4c07102d105be038816e82e301c40b840b9812a02e205bc095016d02f604a80bc82db01c40b6416b80e205aa2fdc6c50bf5180e36286028bff1b142ff46018d8a1802285c6c70a15141e36385068a071b1c28145098d8e1422378c6c30de11bce36186f2a04f025c8134197812e065a90cc6db214d40860399020a1b301c402890d8a42f061410752158556095a909c1e521ff01c487f5211811e04540cd818c810b1704042520f80e207940b447958f2a06740cd8d868f2b36ec0d08e2c8eaf01c40f287568f131e543c4520d85562cc2905c65d092945b60ec806b06b245b2904c5a30b4a451a903c059027d48160f485cf0449480e2e78226889701d4225520183d216da3d1d1250f4543ae27e81488f4f20343d3477f85d201ac0ec83b721d61dfc42387a2a3ff3e541ac8ece8f971ea43e551fd8e621d8e42a87628f07023407982b7008e028a38bc0190e2e1e0a8fdc11302e6055a8fcc035085547de0f280eaa3eb08e412e51f38472096a8f8c4470a7d47be17d86848e8712ec31440cd8e860332880c05100de44028f6c055209947ae2b485daa3d3015483c51e780a241e28f2c10b01112ff628b8bfc811300a40108088a3c744dc05347578eae05a28d7c07102d61d5e00f90d88e9f20d43a7474180ce03340338741108e1d5c8d78156a3c31a3426651df879a08328eec3c90455476e0489146a3b31eec392471d80ce024c38e91b6a3af1d943de51b980ce46e28eac50d0b6d474e8b28212a243448406651d185c643aa3e4c8570f91473e04c82ef01d511c604d84708e7b019c066873d10aa1c94040800704c1473619880eaa39704341125123819a448c0ac4475813611d28e4c07305e203aa042c085238f452c10951bf83b2023c8df48598b72132a415c82b10b2217c38151c58b7213428e1c10d0bb547061ac90fca37f045c1ac9146a37b035c19e51bb807a029a8dcc28b064641b487551b78942019c1f58434a36b019c21a51b3819a1cf442a87d3099901fe033800900fd1d1e3a380cca363019c0bc8158a35f0d4c13d51ad8b7e16c28d5c7290fad1c4e0338712a353) (ReplayFast.packedGroup 6 0xe28fcc01f23f150ee7c28f950c8e3e728ffd1ff010150e63f5851a9c0304d47005437826a503a771c56d27f5365e7718d9b08f2365a771c47b08fa3b8aa1ac6db0de150ce0a98ed4a66310049985431805e09eaa17c56b27f5389e2c38e26a85b1014a15c6ab0fce13baa14c463203d509e2c7849aa84b10142774e199c5238640ce8d7ea84711fc23c8de09c4f19547135421812a007404c802f04ba0b52a0fc09501320b4c167865b280950762b78502a837025404c832f1c2d506637e82d2a3e31b848f854178b0a158c9965415904a1d12713c09b012a126a6d0c0991b4250540ce81a11c4d50566d08095013235ec0cd8db4a827118c2bd5411914a21ec09a88fc9c0338046b8819d1c05503e26b854b09e1503636c81530a9604d428d90a109e1502e2318650a3630254016801d012e46c40e154098dfa071a77cd2cf05a9385e32b82d29b43025404c80971b423be40d38e16a5c312a4970540785aa501600e802f04b90d7e1af8860a8071f9c4288bdca80316642be53ff807a464c8b7883ea7fb025404b86fd038e484c0e453fb8dba1bca9fcc1a7033636b29fbc82110c14fd60d08dbea7e70bdc120827ca7e343ec0ab53ef85e24f829f6c05d01754fae12382490d814fa6360824907454f9e2ca93e5900220442e253e381220b6c3a253e1847209f29efc5cf0b694f7608683d906694f6e3068438a7b3045c89153d7812612ac3e3500785d207843df4f3fa00e16ec2e08f3ea00f401c2df8f3ca7ab16ec2e08f4aa7a7041c15e80baa7a31b4438253cf821a4f360f380ea8913122437f53cb821a4f260f480eaa78f0bbc15453c590b621229e1c4d90af94b7603892dc8beb177c2fa53c188f611e46c153b987221b740f393b8a58b4b1421953bf9b1605f46b853bda2b215f29dcd3b904554eee36e93b98ad64ede1c486f2a5bb01d429d46a3820a36221b0c4a325ba10e21adc35b0d460d82914c3d5245145163239144a76b00f423d80a4a76715e4233539b822a05d49cd53b180be05129d7c61b05054eb60eb811703194eae8d584cca75345bc05153a781f612848915239809a48e29d2c09905f203aa9d1c2fd04f54e8608981171ae54e7e3878726a24701a4891539d822606849cdc1d7031a462c0ac539980c600e29cbc23305660a6a9cac5eb27271b8c3605391815e0b4a3c4c2db063a1e2414d538f8962181c21a5129a2520c7a9c6c68d06454e2e0f5812702e14e261788338a70f19349c2c3ad05320e729c1c80710ca201441486650c964e0634f8702a6ff0b2c19fc10701750cde19f80d5066d4df61ef81bd0dfd4dee1dc937986920e722d2c5a50cde1c0a9bbc58f016a072a9b9d37326eb4dd45508639175d4dd631e863715314dce5dd9371953e18ec5d6536f81720b4a9b6c4790b854dae9b3859f0fbe4da68158702a6cf135c2a384f0a6bf135c9af53658a8e4d8e2cf90e30b8a4d8640a8864a6bf151c87184f126bb1f8c430535b8b0a140a9acc6df0de1050e0a4801f02854d5e20c850aa6ab17ec20084eea6a71aec2fd535185f20f1a9a7c6530d39209e4138484a69b1f3c242534b8b3217129a4c4d70fc213ba9a3c6c50dfd4d1605a849ca6871984381534185fe1a1299fc6e50a854cf6372837ea677209c9935339883a4cde26f8506a66b10742855333821a174c0f49056a6631f8c277532f90521942996c4df0a094cae2118600a65315142e953278cca193a992c21f07bd4c8e1d6839e904f209c3e653219022170a842c41d21094c7e2cc857ea63b1e7c3ea531b90961baa98cc20b0b914c5e09e8508a62b17a42f38038a627154c27784010939473619491cca623087410b80eaa61f15bc2e9530d865e0f82985c32f0d314c2617d930784760aa2982c093011a4c02981c09301224bda980c4c709054bfe0fc83e0a5fb45ac97dc80325f3213437552f78bbe194297ac4d90b014bce03587c3226a43cc3df800f04dd4bc604984ad0f8d4bbe04a810501d54bb600f8256a4b3083492c80a2a5d7017405c52e988e211d41f7822ca5cf017c12e52e58e661ef275ec1e103be3af27e1cfc303ba3b1a971c29725c30fac96fc43525bb476404052db8976078c2959027043a16ba96cc0690a2e2c6c832815ea5af011403480f125a6213c96ac7530e614b4e0d380a2a5a30b7c1e683b6a59f1b1412e52cd808603e414b8080a5970b7c1e687450f4e0eda964c58903954b1e0218435258b47648c952c380a202e2960c127241d4afe06b80d50d014af60519259041d4aee0f58168a57307741ac8156a56f03d4024847f014d4516156823322894ad60f283d704554ace2e886fea563079c11550178a22057a804d017094a12bc8045017a02e128c80652af806a048c092844b255b184430b86c0a55717bc36052a9821a2cc40dd8059059602e40a492a78b164a9636386fea54702540e452a18b1a1bfa94fd10103854a762c780ba87ef0fe41fb86c0a5371f14219510b81220b9488552998b0e12528ffd0f904dd45b61ac916d0eb209b27ebd1ff1fad4a5e8ab82a0a52b0bcc08683d706694a4e840825ca5231654107528f8462466c946d0f904d94a2e25d844aa51312943e3528780e207c40755285807a11fc8c99283a2de0292940c72f24ff1f74268527d80be41c293dc1f302d149e623f84cca4ef007c82551078ea6))) (q (ReplayFast.packedGroup 6 0x19ec074867ca9f30bc413e4e599cb2339c8f48e3c8b630b7c080868f0b6153de23f804901ea128c1f394f724ba1ef489a879f0fae10242aa84caa9ef11fc02480f50a96153c204931d099530962a5854f0aa23092a42d1350865223e447807500e2151c2a98889113e14ec2c9886ca53b1834a42477981a2006c94e80b684a31cd43bc8250a9eb1ac43568542a9e706c405c54f18e461c0aa77c2570c0153b614d878d27c5496607892589b5f069c0cd8daea9d70a2c46d54e9902a1eaaa73c6bf0709539624386fea9c7077ca70c51702b1537e1d3831ea9bb0a1c7b354db834e03c405251fd809a47f2937c58724dd00663ee8018a9b301d403986e10c4921161ac8844a9af1b842a154d5856e029a77fc4911dfd1c6638c84cea9a701d403886bb0d6a150aa5fc6b90a8552ce36686eaa95b08dc130539785c64e5a89cc2e322714a3e143928ea92f195c37f4d6582f607441094cd79aca11f466b53d98f3a21229a2c7c1226a418c3df800d02b14b962f285fca5bf1aec35a853e8c4f0ba48e046238c4e1ad4311510981be034411550c183a235c277fc4930dfd36a66d48eff034236e26d4c1a7033636a27d7c75302ad3896370949692cf1b2c38148cb8cba4d1245bc1d727b1224640a85c4910b037c068822b19d521b6963856d258e15cc448886d12ce22140ba817901be22dc068822b258e151403a806f004e006c22c840111963ebc0a28e2511813ebe26b90c109e5232e013801b028a38944654967910a21b4448817502f24b1c2a2807500de259c2b9845912ae10042e290b509ed345e00b800725bd224644280df116e0344436822b258e038c03888910b6a3a92448c07300e2009c00d817f0ae60514703828f2959221606f88b701a208ac071806f1a2e037c45b80d110da08ac9638027003615cc0a28faf19d521b696388b70a8a1b0c03a806f111e22042b6857308b22224443840109ae13bc3ef87e10ffe20442e2820710da21bc03a806f08b2221420d8891113618e444e489b8b1e49ba442c885111650a444d48b7916e21da7adc4770855394632985fa9a07010c8c9840b0f3e1c9a675c07100de52ca674c7250f7610ca4aed2e5014922de96380e301be15b42b988b70b5e394245bd4d1258e15b42b9807500de1164200895d11621bb4147828d11620a24013801b028a01d403780291a0622dc6728ceb19c20f4c305825d19d2525c1ac8934916f340c07180df02e63d6c2da88b69eb7038c06f806f07b2345e2da8d169a07038c06f807100de16bc681407980f244224aed2c70a8a1bc436486db297e529c728860b126a25744b584d702a63d6aa68c6df070e1bc2a67c25d299b196c37f52c780ea01bc22e519ba3361c9413587c69d4f144c7534f8987ce4b1a7accf5905223e22a65c285050e3522a64d199063d531e1d68384a98b0a2c0c18e3aa98733e40bb8ce4a98301d403884df0a7d52fe07180df0dba16d2a5ec0e301be16caa5dc79f081152e603a807100de35b468185131ac152de6aa817b19f552cea5894b319ce01c403794b582e633eaa59c071296201bc68754b1a96205e40bf8e0aa96338a40ba8e9899ff09d43ac815e99db33fc0b98ceca95f05e479b4cf180e201bc6818cf11a2d22de038806f1a06352c14688b69f5f037c07185b5004e006c0a2807100de3ebc6818cf182e633c27d7c0711f5e05fc70954ad9196082c45e54ab9aae3b540ba8e6a9f5f394406f80d1004e006c0ba81791f5e08ac0a28e329f5f0e1c14788b69ca301cc038806f004e006c69c8eb902ea05147284fa1a9523e843038faea953182c3049014a6d34da440754a780ea3fa2a52d1b90e0d528e38191b9a3722192a50c66b1135524ea499090a93f05e40bf8e0ea8af0aec19a4911a8ae21da470c91111c13896039806f1c4a0a3c66f549d99ca0a3c72550a186920e127adc51b214213ba691cf5b051e348a462c07500e201bc7668d5102f23cba45bc86f118a054c45b549b85160a1c7b154998cb6180aa4bc07500e652562f286249f7301d40378d5105163ee2a49c7eb101d5246825948f804209ea03fc72b0f8201fc21952d183a64b42a46c2dd04c11c36386826ea9171aec35f824aa9130d241cf547583d614a40b551fd81ea076c0d08579249e47f4a3a548784625216175826ea907051409f94818b1a140aa3fc4cb245b48b43eb547d81ce035c115547b81ae03543425479891651de1f7846ea8eb04540d0818ea8e7433c13d5471816e40f405d546f8af20642a36c1d7022e057aa35c105036202daa34c4e528cf0ff43605415804204fa41ec2e304e91e3e030842b09fe117218dc12b0a5e05c218bc1dd02bd0c460498647046e0c44130826f107a1e1418b87a90ce90c46188829d0f1e44f43d4873f063619d2188c3130622505433a5465a8c21b02a31c2210bad518625c83fd08dd517e988944ca8bb20a4402545b82d60e12a2cc9d9149e04d45be5457914204d447c49119222093c45854559c82391c2898e04a8a701c40b5802d01d5279e039827d005e03aa4f2c9e70c5a2792a28c4df0dca1b02a27c57321a151362c485d6a897079c9d246a58b32512c35286a1105720ac325544b8b324e0ca2154498dfa071c0e280590175511e2f285faa88b1b9429c54438b3215eaa20c6630bc6192aa1fc65d016a0b4aa1ec4130842) (q (ReplayFast.packedGroup 6 0x1c0a327c6c30dfe161c15282a320e60a6423095d929a2193ca6895d68c9f40143278831100e38d4aeacb792ba72e0c3528b7a9c6b40148578143044a574c71a95d52b9204d44ea55d98d861bfc2c382a5054641cc2308ba5176e2e045cd84d90b32510c403886529a22d2c36a87030cce2ec4aebc27b0c45573e1d48b569d0756c436186ff091a3a0a743c6db0c3d3a0e741847500460fbc1fe82a5054641cc2fd825d05ae0cf408584589d0711d401183ef20e6573c19690aa9c6b38d474385bf1d05575652586a514a9574e5a289d7171229345bd8b950b464f7aae8d04b08ad573e23a83ef07fa008c15282d70bf60972605c5990b3e302aae6c3fb006a1b0c36e854328d20d240b450058cca4012ad8d5b12b9712e434a55c989b2510aae3c03906a2571627386c0ab87088c2eb55c1ab465702adcc4d92b724bd2ae0d243268e55a41d48a572b7f293cadec63b145d56ee5cd8ba5177213642a994432b7342b427755b78b4630f2adac4e702ca4cfaad9c06304b956c6aaf847507de0cc401195afa0e642ae82584589e773cec26c8bdd2156510a79ccb9b14a62d7c5d28f39169555a6ab48b5aab5b04048d955ab87522932ad4c7ff101d3ce62cc820707623ce2866c1352199569e011825cab4b0a64abb957b2b4e0ea452595a5149d569e5ab8b5b2b4b4bd4997c5df265e2012ad1c32f0d39568625c8698ab3f0be4a2f559d81ca08aaac6d58d2aa14f169e286eaab3715d42e9559980c61272acbd0e3171d5656414959390c61c12ac8cb5914862d549af81a926c9563e12a8600ab1b2084416558b83c6088aac4c1e301d5561e197955e884f109c24e5585949a0ea45ac558385de0cf2ac0c20313d955fe17d869aaafb399c71485bf1cd555ee523957987522d4aabbca5307522d7aabac20b133555ce17d8696aae30e3c1ef556f8242051a500c54d140155b60f18228aacb38c473f85bf1d0940163358bb29e7f0bec3404f3b8a8a3cec2dd85c11e7e13b47194f3baaca40142de8f3aaad7154c2a38b92aad32d8c31d8a8caacf0e2c661556589da3a042de8e2e914322841d488eca8ff03eca3f52e389524b8a95ec0f1257949060ea9240a2170764885408581f60212895c0f32255558e07d9512aac312e423a4ef98df23be203fc0fb00fd4e36080938ca00f01ac803521781ee485a9b5c6d326d50d8607d8360a5b3077c96c516d85d245b2957c4bd255d535625391708e3b03ec38e513381f244ca95ac10d2569524602394d4a8df0bc4a4846a58cca1a92a28c1db28dd50363639450a02f077c80b53db89624f6a927c0f5249d4f3e17993cea7bf135ca0652d383d24f7a7e1c04525a53af675e8fc2aabf195434e528581ea4a12aaec2e50535449e07f9126a0df03f48374b1b80da2c6a51fc17f147d217601e885ca83b1614a0e553b848654eaa84c4a12a1154160f79504aab707bc0cb54db808a536a465c58f119555660f2816aa8eb049ca3a538982164e229d7c2ff275d555e1d890baa43f07d490f52bb824e4aea427c069109d20fe077883eaaab07bc8135553891e0b14aa080bb0042008c15480e908dd55462f18650aa9f1834386554d8d7e0e8aaa2c6fd261d550606a80d7055200dc2375305897e0bec075503b898e170a4b8c09312e2407c4bd49018d720e7247ac56f0bb5160e10f944c8b0308e413d448386920df215cc58112420ae4049808d0122241c2c188f5120220143e784830d1a20a481d4901920e4c14486890111f615bc37e808f012615fc2c985d28b074c144868907120223ec2b786fd011e024c32c90d11226246c26a85d32606164c41888070b052406047809325ea20144148901011e024c97a880510521f3c2c089210572023404884830d1a40ee81d891aa60b241c0478093260a201498f53058b0224843e78829260a240647a865912264c0c48d4833a5f6407a2c0c6fd011e024c04686550ca6246c47a8913260620c43e88807090a100420288fb2a8a24344838581203e135448087918aca140a15cc08d0122550449086570ca6238c48d8913260620cc3c882b9049e22caaa2c08f0126100420288fb0ade5514281554b8a06550e35b90a6aa83246c45995412a86238aaa2c4d50b02241aaa1d543116618f4494554391661bf404680912a86551441988310f221f4415c83ab049e228c489865911ea4c144869549843e551e2ba85daaa8b024c0489326aa870e9c47755418cb6195c4898639124154fe1788280aa7b00cc00f825caa770d8c13f5539847209faa9bc7c7002210ca138cd1704e154d637183812a671af4312553182f2189aa97c0f90e1954b635f8380aa5743ec8c953b987aa4ee2a94c3d929f9549e1f384368e1b345c3865525897e548e0fa85b2907b08dc41e552180be051a9fac4050be93c161d58b149b5f36bc9fa8f04aa3f1614282551d821a1762a8dc6e30bca187aa8cc10b0679545e1d182bb20fd5456372853307014ea601e93a8a1af14ac86b55138b821342a88c23105d209b2961c1032585543e0299048aa1b1b041f8950b8bda00e2a84c3e908f2119aa6ed3110b5205aa845c24121154ea607793a900f93d667ac828b29b9541e02785f30815541625b85b2aa07049c8765501945e28f41278a4ea9ff0cd432b833ca9fb0434111822b066a0cf4a7dc589292d19f60f883c68cf7) (ReplayFast.packedGroup 6 0x11d2b1ac18b0741518e04d858728c61bfc2eb80e901ce568435983d7213e0e740cb80330551579608280b6a8c711d4011858725d2518c05b55c183321184b1b81fb2c72177cae083ab161220c4af288070a8a56c4b1a563b83160d041d15639833258dc0fd83ab161a368e6d98da2ac6f572c2385635961257245854ddd832e37741d056338a2e3632b18cb050756291aa37c10b28dd58be0b48542ac5b0a6497b562b90161f0ab14c34926f60ee436f838721160df2b13c3a716a158962cf8702ac470eac52756218dfa566a8bcd1790d39461e8c3869cac3f1af483f561d8692586e3718380ac331b74853561781ca088ab06c3a716bd582e1d38b0c8fd3054c3f48761030d577e3358bb4abab1b842238538ab9f28f41d38a42ab83429432555bf8aea429aad7d083171d519e1fd9466ab4b4b94311869b2a36437aac8c5490aa630ea6d9c037004636ca9c8c0e901ae4e42ac2c5e30cd6192a98bc3a9262d53be1d58b04a97f0eac5885391866a568298bc3ab160136ce1fe83ef29dd2406a228db30a720f1c48050a58cc21a5279dc09b287a17ec30183fd04aa00e279cd43d0bf537f633086969b6310148414da786924e52486cbab0c762a72327c45500ae11720fdc64f121a121c0fd80e71b4d07ee0d1864f121a121c6d895f903f61a526d8c39d0d7a17ea486d3470c9d07ee04d84b9060207ea327c1a30c9e243424682d305aa0ca4a9e8db11bba039c0f684752102569a6eec19724d536c61ce83a1069e4c5c12e490d8346193c48685d70dfe36c435983a32c16088a486c1a30c9e2434abd4db39b6607b40f894bf074536ce1ce83a10d7207ac2a14db183c6079c1d04dad86920f141ce490d921a039c23a80350046051c1f783fb2486068c327907308c236b41d681e703da07c41e283a30d72150cac295912bce573c1d48f3b148136b6073847507de490c3278461073a0e841a083492c1a3ce4ac28dad0bbe579cae786cb09b24294ae44dad972e2ebc79d8b46921b068c48683a30d661bfa486d2430346193c8398197006a0d4423a839d01d20eb41e395b52af65644af383a92b7d193e19782d105a65684246922f08ea1acc01a83a309eb0e740f6819683f747349c880ea834713d40d181fb0b0e4d1a0fdc1fb08c2193c4864921891a1bfa48dcdfd0d1e3772486c9071236243435289208c9f572cae084870c9e369e23a83fd0bf5368eae584748c9f193c0fd808f08c25692327c2a303f6023c046829908c2568caef95d524861234ad78dad1b66193c1968da30d1a2482327c1fb011a023cad182a32bbe490c2468db31b6257e4152864f006a008c6d3464fab460a8caef847501ce193a6d3c08f011a026c01c846b01d60ef43808da6ab5f56bcb05c0d32c1556be23082992b4657549218487262e56bab0ac2070402287ab09c6e10c51584604d90230a0614141f7813b00715606ac08a5aac1f039c1e3560d83c608a4b05c19701ae582601a84749863167c6185317803e008c0cb80e708e910962c58425262d581e36592f892df167c4b7532190024c820fdc4f503f5580e20d88caabf300acafc55fb89b257eaaffc393195540e65dd95e3175113d6afb829908c257ccaff96032c0e582427a9038ac1319442ef93271759581e5cb8b9f2c0b18dc5ce56038b1e490a27ac4d9016a163c230882d10621f8c40392f50316072409995f509e9580636a83b10e0957fe2c78bab176e490c31b8bb8a65f2ebc9978ba8abe757cc34a55fd806a008c0a255fb8dd6212c3f0880109e24bd4099818b039157e60718474abef163c9a3531389b2163cae488030fc64c4aafac401119557ce25c95f188ea0fbc46555d38b0e490aad8c5870ba556362f186d12b19207e3f3881e9d07092411d85fc83f70a6423095b11d06068c36281fb206a16965bc95d3170107ee2d281faabdf1b2c2a995bba5f657222d2c6c52bde56ec81a85a4ab9f573c52545a5840a57c435285a5174557c63188b98ab771b1481a95baabdf2ee4af19035175107ee3628bbb08ee2edc52a903503f5564e370861e923f1aec35a85388b4b1b4433595510b4a20a41d695928b4b13642f186d12aa220b44188821100e0d04aed92f4840b106ca2341fb974e2e7448f86cb0aa61664ae488071002219440889670b4a17142e1867103f608148d955ed83d6049c0cb55d787622d2aaddd5d72b7657ae2009446abd3407c8569366abcb136441688310fc6201caf241a39d0656c483984610345579e52b83a916c5068e14c95d50b0e1bfc35986ad034557861dc9488abbf12e434041a3abaa577c0d1903997062e1431b8b7c834740e4af381a314ae18dc52741a3a072068caf093270cca1b2c4188829100e218c97a95dd0e09578631b8b9683472e7c26c9327105a20c43f1880725ea15ec0d185a309e257845c955e7973a29545d684d90bbe194441688310fc6201c97a857b0346168c2788b912bc3151429c55d5abbe5754af08ba1175218dc5d355e1abc2578c31b86a5172d579697a81a309e1578e3528b9eabc32e745d6932fa65e5722aefcbb9175618dc5db5469a8d211d2aeec3ad2bb7062c1cf55d98bca3a1a741ce8301ae1b0cad890730dfe123424395d905461164825833d00aa0b5aaecce830972039c06b95b10c9d575e5d28bb717022e6c5d885992b92456471ac6d10cce)))) (q (q (ReplayFast.packedGroup 6 0xe9c5b055e38ab215344e95597a11a163428486bf2d42578c0c59596abc759140e281c90042086c05d5597acd65a842c6850b0a121aec26a8545211a17ec2ff95972d2a578c2a2969f0c7a2a7454a8a8f2cf22a4ab4acb9517122dac5d28ba72d46118c2d19382ab2f212c4288801102a5a8cacb96952d2e0eb426396710b9207e40e556a3972a2dac8198ba4ad2f2dc4b4b8b68ad43163428486bf211a59acb4e818b20721354b48884b2d3e18f4549902913555a7e5c8902913bd5a76b3d839f03ce0712b4dc39d07c25a6617781070671565e424902b10962004acb969721c62e1ab4bd16b20662d9ab4acb9122d62e72af1cbbb17722e7c5ba84632bc55a4e31e8635176540e65dc8b9f16ea118c81c569190025a441d38b5f16a240cc5ab569196222c0c8198b08ad1f0e7c1d080992d055a3604b809907415a2e06780d9045646c2b44d68300725a1e0ca9644ad0b035c2d75683869e0d4401c52a3812e4a8a9d3c093274d5a0607480d7067159fe0a9967d88c63bbab3dc1c5039204141155679898e118cb2c5095873a4254360479189be16343c8567788c61a92aa5c5732a9559662ca9321203d44be034912ea7a31b84b2c53878bc619ac9c393d0ac6b1a841d6864d0afa0a64b1a56758b3e15348dc8966ace7137c3c8567180b602ec9bf966f84360f82b36c653248513e635b84f9214d516e1dc834928b5587e2fd961f0c0559ae2c696698ca64d1ab33c0e503ea427ab32c2570bfd081632c8204acc713742d193830af5598611f8256acbf1b7c1a4839d073e422c0c9819528b51a7e332864b0d3e1c12b2ec1f90389596e99190e2acb300e41a7950cacaf167c865565590061fbc848565387de11cab28c7ef100502de02c80b6a5f34be440e564f8caa490a618c59918611c660f08718ac9b0bc434b560da12227826d3d60d1b4d5706ae08b62ac971b8c2f686c0ac93168c2cc8c40ac8f422c1ce564587460e7cb1dc2f9055158e637e8694ac6f3e5c1458d52ac1b068cafdc655254d57e61a4940ca1a721348694c3b8b4630ea782cf0514ad57ce3299446ab9f1b8436055cb86920f0c1ce559f89721a6a40ec5991006218498f81fbabba431a0d1c1a3170207ec6d386552bf241cc04d959f1b4e195440e86c3207a068cabd41fb9b4e195440e86c303f61bfaad0c66b2b0a43c49e854ef8ca61a52a5fc6c306921b7c360530b96f22deca5f8b7e9b67194c238847309724c2c6d9481d903a53bc32a95872bf241cc04d959faad212e423a8037006a0ff4acf80e507760bec1ce83a10d6640f40cb559f8caa1a14154937b0d3a0ccc8ae83bd0d7218921dec0eb05520ef41ce55698caa1a52a77c81d034641cc230847108e603a425c803707fa53fc154937b29fe2de45c286cb29de291c2c18b7b0b3251ac5bf8da30dc220cc5bb54ff8cae4c2aa5fc59928d5509632b86949e771a54a7f869a90671534419481d9e76068ca5f8b7d0ca62074a1254bf834652fc5c24f3b83462de45bd907308c21664ab486532b423cec6d9959f08e95686329907308c211c4acfc4b92b4a51ac5bf556983462e145be94bf834651c631d8a90a8d7561487895f4a8c7583458854258ca658e298bd3172b9d43262c790c8a15706e416a41a3a156068a9c8cb5d074e2c3a855c6551b4f11cc238907307de008c06b90aa9b4709ec31441a38346368c36194bf14a640f4b1b4da39b4e509440e8db308ea11cc6d19390a84b52fc0d18da7284a294c58885832c195096a5f81a31b4e2e6c5dc84610d9613645298bab0b12174c2a286eb2bf6212c05a87e1284a2dc26eec6cb2ad1369e0d1846117362ee4af78ba48347068c36190730d2a45e425c868508ea1b6c01b83fb07fa369c13d8624920313642f1866b0da25614b1d882d10be2084480870483f7163c0fd4da38b06518a40ec6c50dfe16242c3847108e603a407384b92b4200d41fe83ef2616377415d8600834720740d196370b0e175cae595f9013611d49748023020a51c4a3580b70d660e8cacf839e903b58dcaf981fa8347068c40e8da2ac77178c26c880121de210497a963b2aa1590e14c83a2ac834c4ca1f95c90b3257bc4038bb52bef2194afa543fa87e2d62afac66b0da21c0a40ec1a3103a3ceeafb81fa903b57e42398037006a3cea0d1c81d03454c6e420931a903b1184afa8baf173e2ea499785df09b257242cc82991006201c9bd8865169e42ec36a83ad103a2082afac4612bea58f4add92f789b2177c36595c90b32200c4028807104220a4432834125ee4e1486355f58d9611845cb8ba12ad357242cc880710ca4d0e9a186948347068c23093132ad250fcaf795c1874e2c52a1fc3a716154c4e5ab8817874e2c220d1c817065e568423881fb034650fa480c3ad103b0d041ce481788c220740fd81a3120202d45d78b9f17520b54ae4824d1006205cafa85f4920311840fd80b512024c4c5d095bb8c762a5a480d63d172d2076839846108e211cc07483fb2b762ebc5ba8b9f17521364997881d05321514480956aab7756ec5d08b6b172a136440e855713ad56ee36585532b8256ecb1ec63b152957062a986cb2b762e5a40ec40509de1f9440e87cf10524fd424292f7049a027414c82d4a97f58f4ae094beac7f1ffcae4563dab8206640fd847109724c2cabb563b853258eab1ccdb32722) (q (ReplayFast.packedGroup 6 0x25bc5c0891d171e5bc40c596e30c01109eaa58b7117022edc26394632c5242bc4ee8b8f0aaa596204fc09f172a434c04f82b52a962de45b48909120a109c5ce86532de242bc0c58b870b5a5a542a384d70c021f84b4884ef2c5210045a1938b13aa2a54af9860302a654e45cc82691d71180642f9342884f199426393132c5242bc5a189d52d2a1b542aa94a2813f027c30084270cb2106c2fd85e90bce5ada300c09f056a2dac231943f2c5242bc5a289d717125a842d685a302a636cc41188fc813f423415a86012a9642bc2d69695013e16b4b1485a516ca2ddc59f89d11b6623f4231815310474e2c777409fad2a58a426c95852a9a36ccb3688fd0372062c0d981b72716500440188070fde2194afa809f167a273c8488b66813f17c40cc8463138e37dc7a58e7d1dde18fc04f81730226208c87a8136ab0b1a942318b3d139e2d9c3149153212155364ef8b91169a5954b5246018c02434e20d84270cb20ad4b0f85fb012e5994b448901ad2a21b2300c2b52a965b1c30086b90d7a2404b3c90a71ca2151420090d28c0318042a390af2d4d18062cc90d30c02100442f95f512024e44af99678a80712dc23853d589ca1b029b6c40109292cb687a87bc8c0313643f0880109de13c4a0084010266062c30045a596ca2de45c084630b492c6601080330289271e26c94d10b321a94ae4946b10061fbc9b68b19138e4244596536da11a1ba42f88db32cda23f40dc81b7036618fc6fb8e7d1e96208c07887331f854d5640187e322d14d0e369859f26854d462cf8e34a61713742ca9090a46f1994b00496f92de21b281cc1452db13ed61d19351073d377640395f696e710842ff48fdad92194cb0f85fd00c648da314c6650daa1c0a240c4b708dd0ad6aa582b516f22e545cf931309022e7431e8a948903154c48489050d8a194c37f96d5168612045cc95f30802108420996bf2d060e741d68bdd109621243f0902b09de438c26a96b5170d120631a8a94856b0ad45dc908d16ea118c58a8ba92a962e14493892b0d8a40e42cc95c90ca65bc4a3583a7100a062c0c98195176a2d8c3e785e52be64b946d986ff08021084209943d036656e424082392ad64f5431496b28d3f1794ac642b5a11a552c15a869f1f6a23f46ee96cf0aa613645b985990cca259c318885f10ca2dbc3f08801102a179427893552802171409986fd031659726eec6c50ca61bfcb6a930b08c6377291ac343246a04da985c55311ee23cc59e96f10b32062ca01940122d2201c20088652be657d45b748fdaa9623f45b288f908c6166498585a52be6194cb7884210826062cb4196bf263e0e7440383ad10ca431a7dacb81123a24645b896b109b2154c7da8bb7098e170c3188811101e2ec43f0880120561794278916926aa5004863813308021bf40c583ad0bfe59c40e44fb58aa6194cb788ddd0316500440188010fc620449b691688d3f4234aa582b528c65b1c2a9869f0d7a434c2008e511f69434e8b496270fbe118cb1f469faa964234b63869f1f6b59e4480d6772c4d1a7e32996d30316500440187e322d2589c20084632be6590215ad54b16f613645d28b6b08c650fc15a96a1174e19947da869f2d9224041d695a121a62e8ca92958c92032e9448783a1213e0e7c84582fb06821ae431089011745434e3658ba52b421c145d1886121a6553234fcba50316064c0ca96a3100a201c9c1882910ca164cac2869f264e2e8c1d682990dc2111c1ce86bf2c5d3ed65d295e126f6062c14c96a328ba4c9a15ad43f174a2c2c4858b6b121e194c6d996f103165a8c40287cf105256145d195f325ca1004210917d090a5b3415a869d07a63ed2b78c6532da6587c1a7835128795b7637096dcadab57841dc96d526f55bbeac996ed85fe09eab75c44708b95ba611d93c6adcf1c2c3d8840aadcb17942ff56e390025002ac6c4472b25240626c890105325632aa6d6c9088e1b84312853921165532b70c65325c95b7e3298602adbb111c31256db8d9e1c848b45089a1121baa300d6c920fe591430080210dfa5b660e281c9020a02eab6bc4d920655b5674181b3278e0f82b69d6c920fe17f29c9c6c50bca4e4ab68c3ad2c8d5b3e23195eea8031364a0056898bd2179cb4444278b1e196405984268c531b842d9852b097e18a2b66d17d04ae5b2e1a7839caccb06540c980970bd2179c83096652d115b2635e85e92c895b1e58296c5874e2d4ab61d0e321762f22b33c0d92ccd5b0604b80252d1d5afe7419696ad7b5a0c1ce5697ad2e5a22b5dc097005e59120d1c1a309295ae60b5837aaa971074aa556b7921e242cb4456b58ca61b149728e250dc208fcb4456b38d8a38949e856b18b322e6aad4c4632b5159662ca96590b86118c40987ef2b2d4c868b5859526415abe1d38afeab2f2e3c4ee8b4b2b2e5ab626e9090ac4f589c58156ab8bc6198c32656a98d9e1b345a055a98b8656a42bf56a7960e0e9c5aa5597973616545c7554bab2e1634aa556958b3e16645c355978b1a59ccacb56658b66534aacbd597027a5994b4a56a597222dcc5ce9429176d5a56b35908d2d4240e4b4a96a50c7a2a54547967715395a965c88b73173a2edc36992f988c64be2b50cb9517122dac5d28ba72cc7118cb3156658d7a0d3cb32569f951a0e9c540569781c20aa2b4ad5e313ae15445c456799626) (ReplayFast.packedGroup 6 0x13ba08eccb50e121c8c1a985df2d2a1b2cb53932f09ba066461a90e30316217c430964510821fbc117811d0a361c6c3b593ac8e4732d4384872310662f5a997c3ad073e062c4164bd7960e2bfc2ca84dd17ba21243f58bd690671b1cb5483a716aa20cc23196271136377631b8b608e4732d438481992d8e4bdc5ed86372c4e59e42c786550e460d16580834507622bfa391c4612d520e9c5aa943f0e46062cb2d4cb5ac7a1c2264dd0e32c0e21824e3c54d2ad62dda492d43910911c26158809f06aa1b1c4928cb509be4fd4384937b2bc21b9412c819327d60aa407485b328d216645dc8b151542093c31c89c71efd1c2636384df0b322ee45a786d50e12062c64d8299073a0eb4383885f10024c7c231926116e9326e5dc85df169e16648788c9b177620c4afd880716ea118c98f470997720e7c1d193e9075a0a6437095df0e1132d649282b117824fd465a937b2bc2422c0c5819328b61b8c2cc8bb917262ed46ee916a996b24941aa82b1196a062c2cc8b93186a45ac1d68805073a20a414c8c9a996b16641cf83a3075a0a64b61885f21de326e5dc8b4f0bbe194487889c788c62eecafd8b74924b0ac45cf482d8a9a271a314c56526590d5e20081a38caa068c24a859308c215ea1aad5f505622ea4a21835506921acc1a082b117722d3c2ef86d5173e13642cc8821100620b4430857b2c6a118c5dd889b16e90d569fa944305622ee4158809f0bbe0d54af0818b26f60a645cf932f2802118c4028b751052193433086652ad22eea1aac5df0562027c0cc8b4f173e1b5426c85992c5a062ca00892522b2200c4028807075a20844148865073a0d541ab93870c521c0c14c908b176a2eec330932f08c62dd444d86af193632d42999612ac5b16642ef839f07460eb414c932f21e21c242318bbb0cc255a45ba5629888e11529fac2b127ea2c528acc5992802456485d50f18cca18a4878864c964b0e9c59255f58562027c5d748dfa2c2132a1a2c55316122c4447188df16022bfc26c85df0d9e2f74425885110a61f8442088150f5a45a42788343068a101420184070e221c543eb874f026e082c1e885c50b92166c2cb8101099a0c343df54ed874e2d5a9fac3a705622d8a9e1c7af0e614bee97d93c2a46b0b6ca764bad8c5a18ec575492597262e7c494892517722d3cab584d70b2a45ac2ef86d927ea57d45d688030806101c0aa87e3104248d49b3544385622e129ecd3d917b950fe2ca936d2be94ff62ab8549141d4fd636c81530b2a2eb240cc4631fe117d640c85f4903f207c9fa4badac5a15f2158c09f05622e841588bad1749424e1d68c348ff703343fd85a6975b42bc5d64eef8692591c2414bad85622eb42d693fd172a424c6d3962916d6118cacb8eeea7fb0ac42c7964f21272e9c757c639152d30d636984dd0b464ef43834bc180665a1a5d6d43f056342bc15843bd8a8a429a158cc35013e0ac46188b972c522e2c5d58b4713b2137484887ed0fe2200443294430c52118c5d6966d16d90ac661a809f0b5a2f041de82b12c52565c2cc8b8f16222d2c4ee815304b22a741278eae856358a4acb859927fa0ac46d39093049e2c1c5818aff2cfe2702849ca8f212659f29fed6292b2e16649fe8da704b23dfcb44969188c62d9ab44ceaf1efe118c59e8153139d565e9c5816d00660d44b2243bd978230d41de858f2c9e58a42cc9655176e2e3cacb89dd0fe21fbc2a78865102659962e186890e050ef65e085ad186a027c2cc886d0b1e593c361903d2c520ef4158858f2c9e4ff2158c2b10cca2c4c1278a9e856359542cc870310be218487787ef2c7e0ac45838aff2d5a27029fec5992c52096475790930c722e445a6815313bd424e4d58a8b02a62a4a1ded38b02da05bc9fe909300660d4407280e707792f0661a962917362f045ce966d2cca486c5cc862f15295996b3287ed0fc22e1c5bc8b692ce3151c6d8566d8b1e593a5e0d6952c522f0443087ef2cca486c3158b98978318a45e05665ad2a2e1c5bc8b4321622752384d63f21e21c229c0d3810c9930d6ad08c35262642bcb3296270b320e9ca3196a708c651ac80f8b0f100e200490c88651022151487183cb0b8959965a89385a8c65a9c2ef84630da6137480f8803100a201c410882910ca0d04328938521c51a86350857c986b027cac2858f2c9e30d45b0858f2c9e0e9c58956358b32177c33287092c6a1c0a61ac6392d3d2f3e0ba8ec497832f3c61a8bc10cca597c1d68708979f1b4c8718703075a1994b2f8bceacbb1b4c3329369a6d21712b2cc5990b3e30dab2ac6d30daa2d02b20c5990b3e2832acad5952c7f177c32653e9a7d25912b17c24f135558b6b28851aac3f12dc2d7560b8972519c23a55f7a8ba192a910c075244157d69aa93c2ab43027cac2d60b16b52f6e231840522d256e43f2818b105258b41d14b2797b60e9c593554d87123b8a40cc7ff1031552e34e91e908b1528e1fb844aa92714f429f84bb0b653bbe5a28b8913ae054c2d18eeea07300840199038a69b4d3440252fd838a071c869c059028940be17f94729cfb17ec6d9c06304ad2f5e84889c0963f40bc37549c78d9a4bf24b7c4bf0b5d23f6095816c90472c7c1d38bd6884f524c2e142b5aca2407a04fc09f0dd20ad21ffc4e5087e0ffa04fc09f174a434c04f82b51736552c2138653215e))) (q (ReplayFast.packedGroup 6 0x164c8b48da726d91c6e1d380ad0fe25b1c5ab8bdb16a2027c2c486cb0dd61c6c425445b888e15a422d4b1785e60f1a3f8d6790c6e02b2384c6e30c411aae26e908e815b02b458b809f0b121aac38495c08d570d241a0809f2b822e145dc8b93169e177c26b86d90d561fc42c189e10b26423a58bc09f0d7256fa559c3890de1271e10f85892a8d23ae2ba93b69047197c37f4803849e2b1a384c21f23d502b605687092b82027c3f1c21f0b1247aa384c09f0ad71b742b590a6868b4eec04f40ad815a1c243f18803188e302462b84d7080a168c27787df0ffe15f40c5834490072dd45ed8b9e8fc702b45c28709813e1624aa4834503161c245cd8b270fc62f8c1d38b2a8fc713642d1857d10061f8c8b4840510451c26989870911d62f641d38b228e130d140c5870911d72f6cb1348b38dbe56fa384c7092126597a384c5a309ba2d4c2be880710ca555c1d38b16868b027c2c490392c8902b6b5d809f0b120d14ae0821f0e1219542eb88b30b6e038c25b849b013e19542c4821f0bae22cc05690569167064cb33470997722e7c5c986d30e1219945dd48af82a6225636991530e05213636986d5179120ce2c9858290431f243ea46718db656fa1a2c09f0b1255241a28821013e19c45934821813e0d1441086718ce21b7c26c85892b36551c2c981e91f6a16dc0c581b1096e15f424b93311005208604f85892c9e2ca433886c90db61994384862b18211c262d186490e06062c42f88af074519c6adf809e8c931b4c2d184dd277a1c0a1a2c09f0b1255241a2464581ae16da1a2c09f0b12593c40b8be90c722aca158c62b16b9092626c84dd1829068e2c68504823b5174819409f823a068c04f8ba08347027c08e8bab04921ae435f81a3023a027c32286490b1a0ac42a28559265a140ca608895027a1044b4142b1813e0d141248349034604741584649813e09241a081a3023a20845cb8b7d0b3213643244645813e09241a081a3023a19c45cb8b8b0d9630c437584dd1096212440090ef108240ac322901e8c931b2c37595ef1096212487788412056191632486452701092604f884d068a1634b5d81a3023a20cc1dc937b0e12137ca06824905520bbc45985450a06104420f969691672e5c36585990dd6214440a92ff0b8920ce04f81a3023a20cc04f811d03460d14158cb97056223aa384c09f034604743388b9717161b342ca84dd0e1119c62a68670909b068c08e809f10422e5c2cc86cb25f62df2419c55913b120862a98b7c8ce315645084357876230d21aac54d181d0d1608e95a08347027c08e82b1175d04760d182b1023a2ea20d1d5bb023b0474158809f121a2ee208ec35706aa04741a8834f0d721afc41081a30ab221ec33841a386ae20840d18355023a0d241a8834f0d7e0ac4459858d0b3224144848565068920861aa88210aa651c2410c355023a10961a085df0d9618ec54a88331521068e1ab8355023a068cb45834906a20d3c35c86bf0ce24c4c212863b074e2a32338c58d0a8a53041a2c5050a0604f42088038834704741aa83490332068c1a28b04834704741aa834129da19c42ef86cb0c6e0e9c5b08b5309b24bdc410942b08c6200c20081a32c4d0d5e08e83572d2a0d241aa96a90562578c426483389b24c6a1abc355023a0d241ab8b09160e15345eb435786ae0d5408e8349106653b21abc3550bbe04741a48341056206644e396c70c6e59e41a294ed270a589c2c796a929da1364410942b10060d5a1aac11d05622e7c1a48b4f124e24aca3483550b1a177c2cc86d524c22dd4231946b176a20ac330862906a20d3c35e86b9027a00e4a86c4490c3d542e930865ea98f1a3c8a15469856204741a083490bbe2d3c5c986d9173e165426e88410fda5832a21c6e10d8250fe2f5950aa873195420c8494a78b1fac81584dd0b46146c383814b298d047608e95bb2789068e2c781a2a7eb155c4db53d18b4607ea9e2c11d05622ea29c3c6d302a6555c8a9d1530a354be63ee87768e1307ec375411d8e1204742ac85530a8a2f04b5d95e313a221dc363858d09be4cb4281813d082218b49e889da823b1c2404f811d1219431e26c81fb90962124400902b03f615f265ac63b1501047608e8cb50e121b2c31b863b153e57ec97c8a8e91db14140d793e891d71664459c6cb109b213437548af853243bcb1f411d823a32d438486cb0b3218ec45988af151522ceaf088eb152122be2cc86370d9618ec54888b3115e4bdc5ed84650dd6212c4248851100240ac40a9401218e17142e181cf076603fc8d9484d909221448158815218e17141d681f92ae120763f08600823b1c2408e855913821c2408e8559074e2732338c5532d890476a318cb50e12047458089c104161b2c2cc9154884b2c044e0820b15fe2f7442888152695047608e867109be1b1c65a870917825aec15885990c6e0e9c5b084250dca4fa40c5881d218e0eb41c98eee903b217c40093c5263d10964e688ed09be16343638b3b207e212c424884d21de40ac40e938708c2118c9c88b510dc21954212950d09294f16231926116a119c665a87090d96166433883a7160a4bee39183ad073e23ae0c592fa8e471b2c9e246718b3218dc3658b5311d623bc5b092f717b611945a8858f0e36204442f85c30b8a431c38181d301fe19c48d9471b96a613643f0880106ae) (q (ReplayFast.packedGroup 6 0x531224bc4990dfa125ab1ec1d126614b160bc807f20c6211c00a8005258922de04788b6ac6b015485e562d88d6027ab13c32d064e03aab08d1350869583623c8f4cac0f0bd49e55187a30e1a52b02ce691aaa05d476950bb8b3242eaafac0e501ce1a02af7c1650701578e6a58ddcabbf1adc35c8130ab93025c04c80d901b649acb6055c5820602ea20bc5e7082e17eaaddc6bd0d6a0dfaad0c7650e4d565e30c86c0aae3087c964556b8dc61892878d6830b1a43c401c55498bd2094c2fe550b81aa5672629c1cb038e04849d84c0bac92302c62954f183ce070aa76c5e928d152d601c81952d1d4f5637293d4a6ab4d54ae4436f86de1b02a58d4b11a1e52d467354dd88461272a4dc6e12b8951c604b8099074551a632985fca85b51ec34d538181364e02a15c5b32a0a509e0fa839ea7b3033c06d8334a76f03a49db53c583d605aa9dec0630bf5440e0729102a77751ec93a53b781ae0cd2927c049249d39f635e823d1cf94bb601992ec9f473e8c6b3828b1f954e163ff931ea7030fbc01c50878d96421a9b6d31b1c6233bc0bc8e10a6af056400687c6a663044c0ac532d865e0b5a98dcd151a0205fc7514d1582e605d468a429d8c8e0a72989c3fb08dd4bfe1c0837d03e205aa322c0d30c894beea5e92dca5ef0bf413e52e986021a12931c517116d46568ca837aa2cf139c09850f182760654b4e50938dc6352c360508f807e464a5e4cbc91a3a526c7ab503987023e3609586c09eef1b943f84ddd8dca57126a5c34b1a9530de0899166979330dc5e44d4b869a00e26a0c6850d35315e62b8f8d052e34e262bc28d051e352a623c2ff04f92c7e3658b1e86230bac1884c398d9653c2605c59f18712f666058bd8986f0a441428d2e982f41141dec6df07110d161a283bc98131b94273834d0d812f962c69023007204ec2824be3816a509a5efd4450dca1afc1be4bd9981a168c60b4bd7ac82285c2d18a0e97933e1ca4d8d40978301840a24b2382ce4cfa476c6df11d927a62c49242938b048c09286c0909b1b2c42648ed869a0df238fc71f1f0e0a3c6a048eb87260df2411c8bd0c6a25221aec26906b91fc61c996b88e3f0a3414b8d2e8d570ec48ac43bb8776498a235c5890dfd0ef64118bde868b23b42a488ed0aae27aa056c09f0b1200642a2871f0159085e1778338815b00642a2809f0b1202b41a496bb17820d1432a889b0bb6174c356821d042e11ac0d883a32c8a0e7c84582a700524154a6e869927ba0e021a2c0190a8a1aac1a280ad0fe20064ae086e507791fc600c88eb0fe2152431b8b90938712ec22e48eb91d65702476cbd90aa227a2475c0190a8a2f24056482397ca152c4f940ad8032151404f8589015a195444d85db0ba61acc10b8fb5036211ae24d92e908d6417a056c0ad068b18dcb3c42b1856215242ab89c485632c8c2a889c2815b57040569463068a177c04f858911d6551cacd86b9042e164c2db80e9078e0e7414c8b1321e22bfa056c09f11d61b6c1d382b12cf1006604f80ad1046006236cc6d909ba118c2d184252ca215ea411c56f0ae3027c12fc5890e3d0066056825f0032027c2c486bf0ae2140c28286e906920e341a7813d08320d440cc841120c211bc7f788230d0e176c7f981af0376484c2508f131bca3b4c9d680f508f61db43ee84cc90471b1c2c48822906714fc93d8538803315c405680191066027c36388ed042e162437f95450b6e12ec10e880388ba1386327904a803315c4056809f17ae097c2c48be3013e1b1c44d85890dfe1a1c5e086e90b7223b410b8803071a565c7da951f0a1639a4aa28ed30362138486b841f022616dc7f980691bca11cc8308fe7093e023407a80451fde08bc1f5801909a12fa6a018da690671b1c04f8589282e137c372883297c7505c40185da97af02b4363809f0b12208c2b880ad0d57027c32fc5890832434428584e10b12176c2e981bb20be125a2b8c0ad0ade027a12fc0ad0d8e027c2c485710cbe226c5eb86bf0d720d3c1a48505027a4edc12f838d1eee249c35596111fde2ee42318b9e906720cc9f44bd7ab82027c2b880ad0b122f5ca8f84f90a152f6e15b93a897af027c476880317931b7c85348ed813e16242ed465f8cbe5702401c217035e3ed232fc5710cbe1ae41a493b68cbf027c2c48571015a200c2ed809f0b12490c32f8bd72cbe0f1436f86c7179223b25ebc09f0b12542c9214bc98832566c28590d7164f458c22b4803813e02b42c492430ae2197c59388030bb517d62fa903296570e4c1bd4b2981aa034c1e34b27813e3ed4b338217289924361c98380906706bc2ed4803835e4d5a355c803164115c604f80ad0ae257020fdc6d3278902b60fd890d015910962d186aa83f702b421281fa8e37136426b8c3683f702b40fd94712c7a18ec5ed8a8f0d96027c2c48b2683f71c6c0568b290fe2027cb0281fb0c6e2d320fdc6cf0dd6136441981fa96532f0404f821f26f60ee41f082ef05525a6c584c021028a4b223f8c63717051c6ea3196c70e360d243598341015a1fc444d85df1652589c20283a716122bfc26c86cf28552ca65ab8b3b16a21364367942c8fe35b1c38d8349068202b43f885df074e2c2457f84d90d9e4f623f8cddd01591c6ea3187f1015a5b1c38d8b0917b62c0c04f8b090b121b2c593c6eb0caa136442581fb0fc2) (ReplayFast.packedGroup 6 0x5a260f281c4a78b049c9e2567f80a641c2b33c05302895996084822aaca312d41fa844a901b1824a438785101a1902ad0d2f3086a2966008801704c127ae2cf89eb0416081c4cf49eb93d6080c52c552f87de1202a75c4b3094e170aa64c65705a152e608f816ca95f0bfc14054a783e205baa50c0f929920202a2dc4a1099950ce36e8567214d326e2a68c9aa61f161498753f7826a13da997c5eb0892189296ed3f70e0d4b568118502a47f139c29f51a380c64e028bfc81110be59928aac5492ca144be038968f024e00e2863c2dd2a5d4286151809e8e2b0fa40278714a02306d40cb500180ce468a7f4c18f2b42464a7bbc4792a0d38cea9d844b294600dc1b6827e99e3077c2889330932312bc92e49798946144c92e497781320bdc075496389520fac21949358b7a075490b492f824e556a492c1df247d236e1f3889789da1022435d4db25aa213a434c1791d5914567cc83591fb510c607c808083fb01e40fe843111fe145437480df00e6009c1c9945b071d20b620e865b288d1fc639591928ddb1ed420545158a8a242ca5988492056038c06f85b50a2a151448580e301be16d4a598849205601d403980710b3e438c61c8fe91f360eb4330860b06f6188c49a451580e6167c41690e288631454485896308621bb40a980e301be16d448580712cfe5a5c76a46ed8dda10c407180df0b6a01e448588692cfe24ec435888900e601c43f883d5214122260388cf1111238cc0bc8e12911305d40bf8ea490d7242c06f80d100e208ac4a78cf1041638cc0ba8ea490d3258c48546ed83fa242c013801b028a1bb42b9967e86bf1b4c1af90e28fe301c43f8943312751fc6039807106920e02218c90b113e10c4436451591b625d20fec0e301be16d403c890b10d621b40fe89750fe21452416c9911f351fc63f8892f2d365a9a3f8c07300e214541d690a08a2b5a6c39141fd90d6038c06f85b503fa038c06f85b5297221b448580d100e601c428a889f0a9e3eac77a81791ea208ac1ec94eb1fa1145603a80711daa3fe42898fe883fb1b4c485854d00e63eac0388ef500ea404428a892529721fc40bc80f703a2222c2a686d30e460ba40fe47f19216153403dc6d322a901e6485807900f621b436e84310a9e23fa03dc90b00f2249c2ac887680f301ec03c86ed90da249a03cc07900f6148c48580e101be01d403987f1124e1b7c36d86dd078e599c4b583b10dda40043058f9e8ddb1b7403c890b01be0344013801b0ae61bb40a2822b19d610c23f8c59f1215148e485894f10da1b740a6c59f127d01ee03c802700361ba40a6859300f62204291893f0dca4b742b2838d028a2212291c07900f605344858595128101ee0a6890b0dd201e403d88e91216038406f80d107620f1c1158877071a082c795407b8dca01ea0fec6eb10a2205442487eb1096200426e882d203e170c28d808f094244ba0a6c6e900f2037c03980270e460eb47bb81fd121601e40a6872301a2037c11586e900e6009c00d838d118a33ac0a287f10dc2148c10589490aca182c7cc45239e6e148c79a47f1927e0ec449741fd80f2053406880df04561ba4071807100de14342da81fd071a1b9e76a94af1aad07f628680df00f21ba403980270e460eb43f8414d80f2220439183b1112e21f203cd6a101c6431c06f85b52d12242c03c86e907921b24032814d10d2222437587231872214417688150b8a170c0fe8209094e03343a387a50f8a1b9c1a983b68dcf1b9c3028439071e529a0a6c6e907921b2499790290e4630e442482ed0fd625dc3718979084a05324bcc0712d4a24c24bbc72318720bb437483c90d921b9c1a9814d12ee19ac4bc414da052214440a90cb10921fac26e882d0a3605348bf532f8d724cbc44548978dc6225ca508c38a65f4cbc39156a1a18e01e4b50890aad4f01cc0388fab06b23bd2b52c38f28655a8e1d687228237046c08984f092d318b44b456a18a9a5a6e2ac8888ad13431c43554a989ae1462492c72306b22494a59499180e20d6476a49638b3e21b2480c0f7041a452c8c948db90da21ae03d890a8863167c4444079a18e242c480807880f7167c2cc896280f3431c07180df00e601c44ba807b00f23ad42da965e80f301ec46d889f218e01c4037807904c70a3c67d407992ea21ac48580e301be01d4037806502a605340a8893b0dc626442da967f04c6099c6ab80791fd101ee86388db2d12242c07180df00e601bc03d889f0b6a59fc69c817918ae0f64791407ba18e242c07180e101be01d41c786e3132216d4b3f8685295101e6217843100f601e2b4bc353071d5a261c7890b01c6037c03a807300e21b8c4c885b52cfe3ae43058ee89ffb199c7fe5687883a3942b3fc59f12e9599e2cf892ea18f431c07180df0aca599ab3ec55322a9431e07180df218e599e2d992dca18f1b7449385450d921ae448588f90dd624142cc90c6a9831594a60565f80ea01cc7c985171f35596e03980710d7a1ad41c0418981f603fc0c4539fa73e0202b28d0bf2692212ab27c6532c931074a2356478c36311a38bc2310e2e5442acdc5872b3501fe251807ea71b0b849c6563d82e658f2b20c5872a8d50e62c59438a6571964995549181e652427e1c0f11f85552632d9548a98b047caac519b80d6466a88fc069223d4b2e0e992caa68b01a49a24499850e))))) (q (q (q (ReplayFast.packedGroup 6 0x25c1e383a325d2263c35c974b132625fc37883d511a646c414688ab199e34140ce8d0c9607036c017827b0132025c4c683a2931f036c06e8685005e0a0cba9860b12fd263635c95329153025404b81c30136390c73685f31152361a49bc095278224da4b6cd770be6360a49bc09b012a125c04c8e451caa36245818e6e90e721cc46ec0cf003a412a439c8731133026404b926890e7237443980d9005a0074017897f0c16264c49b889902d2234c12e896d02a60a2467a497f81b6037434280db005e0a0c04d8d33013225fc69d8607131d25b630590af12d9262e35c947092ff34ac3238d3a91bb026404b88dd0d720e8a46ec099012e237435e83a291bb5a3406d802f0c4a5c54a3848d9833a083a467c0dd01b216da466c7c51b41231e1d88d4e917f2c6c45dd1d728a122b6215845890e721cc4568997013234f404d8d5f0c8e358c06e80db12fe341c34048ad812a036c067801d013200bc45d94d104ba34844569267059d22b604a8cd3013234f415993d9115a0a4c6a248bb8c0a036c017827b1a620074ba680991a7a0a2445d913f227122ee04c8d3d012a4e5c6694873aea2237446c88cf0c5e036401690af1a0e231c45f8171117633f40a98872917f233406c80cf29a222fc439822b04163442467c0db003a00bcba788ce91b3262c317862b11b1262e4c58633119d23764c6862f11b9341e018801d1c4e1174b85845892ff037406c85b3012e341c04d8d6112fd5d4e6b186091a615d4646980db003a00bcba7c27d1a620a24ba6c25d1a415d2e04c8d3d0136357c6b18647132e57644c757498cb217eaba3c65724855d1620c849cab1f196c214958eae870b54ba0c1070171533636294ccae7f0e6c360572d8d8a5cb2b9ed1e907c55cdeb9b8b84ae7712f48fb57398226077c0ac5737880a2dd2b9ac6b328e15cce1ea921eae634724310572bae562df2b97ca971742093c585572d858e0962b95c24f16095ca63638b7aae4f1bec2e951d9a3b2258ab92c21f0ba95c8e3dd87b0a667128c951d04312c530b607a896308f62572615c1dd266130a607d9190984f08ec8d14ae181ce1be482b4acf9842156450349618aa6155c510495f8aa6155c51149598df61be44ac48c1ac0e1a5231bc6371181256634e93330bb523064af89591181257e36186c72e4630524acc6c50d862e4c31d88c38aae2842460c6c30d8e26cc564855715c118de2a286c51182230c4af8557137218dc31689bd12b226ea4afc8c30d862a82461c5450d8a1b0c461862f0c76257c9b989598d5a1abc223861f0d6214e425f853f03e61be433c972712b1257e3618bb492b719e434b48c38d8a1b0c5d785451182154c2ab88c30a8a23042ab86350d8a111c51348c38a8a230a4acc07102661bec36380eb25465042461c6fb0d8a1174327904d0bb6287a460c6c50d5e1ab436186c70df21ac446088c312b630ac4ac86350c7a309cb9297291851230e35786ad0d861b1c37c86b10c5e18ec31c8c2d12be2584b958c2e91831b1435786ad0d861b1c37c86b111822b3c4618ad70c6e18b456a8ad12e57111cb94c53f0c3e14e40f984bf0cf203acb93c69d02161172b92c6c50d8e111c61357238d8a1b1c607863b1591236e02688daa1cf040487357218dc60e12b09c4472c255c7ea57953f0d2d5c760f191caa12b0e6caaa9094a5431b1c950571b87f611d2b8cc6c706fa0e040f89039281a05aab8bc2a507455c561b8827aae27196c16b57118cb617f2b87c1090449108e2c584230a05578eaf18038ac0f12fcb03542783de509ab86c6c507e6124c32d93ecae1715bc215570983ae073c0ed8ea4ae0f019c034806d19f95ace07c82970d1e5acab82c5bf04215c0e03380f905b60332b80c51f28e55bfe11c92e6adfb5b0c1489198adf716644b3515389ae1b4c871859f0a8e454ab6dc589032d4b562c692d4ab8b0144ae2554f8aa65b6aa09c0610a05428e84184d721452bde26e941295e3553c5788af6adf3196430156f78b1a1422b30c6fb0389553e0d38af69fab3f543058f8e9df70ba41394e1b8962553a581c2b308fa2c0a6d2c0ef010136860e980ff0e8d1c0e381829305123e1a381cf63051a3d5a350c59920561ffc350870298cf162c2854af995f23612631cd8b1c4206747184af99c56067470d4af79b6e066c6d24af183423bea472caf111ca2bd457e862b15f12bce1278bae95e3318c57b8af30c622bc257fcb47049e2bfa57bc62d0c6e2bda631c6350c7618f46314c6580aa5982472c8e518ce18cc63248e58c5e18e463548a9915223941598da084a3011c15b8251292150c6a1880eaad870104b6156f5852e4672b79c04123255bc61808680a96f52dc0c281791da521a6b78818510d15bc6692817b19e95b8e140827d06da433ab6ac033027d5b4e01e80a2ad9f045c0ac56cd938a04fa952c58525495b2608b818e9ac335842bc8d5ea333466418e56c585be4412747c1d31d1d5b0e148807cad830fac2548434ad7f00f48c949c981422722b5dc1f302dd439e17090e727191e2611982ad0f11474e0e891d302ad5ade0b98d7ead6b024416d82ad21d15ace16d8322ad5b3e4c1ac8fd48f731ee439d56a980aa097412b96a78cb617ea4d2ca77134a082c52e524b81fe492ab52c24105ee09eab50c11f22b605a2b4dc58100aa0354825567bacf6) (q (ReplayFast.packedGroup 6 0x126c0208331065e0aac6438ca501461cd439482950101329636183930d8e066468281431a7a069c0ba8ca303ca327264ac3a9146d322e0d381a11946562c64f449b99160cbc24d8c869927018c215449b98fe322c64a82bb1a0e1b14a02849b0e2a0cc4194832f05561a1c6528c9308fe320e3618c82992703ec36186c727fe20fc39d83932762324a652c0fb0d8a1b0c3638063085611dc9ff883f0e760e4c5e08c939a7a1f740ba84cd193a127c8fb4c8981de4ffa643c6c30726320263fc32f18fd320e1c98cba98ff1b0c1c98cc0828f01640a34c7d88f2385c3238c7b8faa1f2423444c19b4e130224dc329065e126c07b80ef1942457c63d449b98fa1c5436286c706520cbc155849b195e3324653915f0576018c6e18c871a0e3d6c9ff449b98fa1c54363832f0556322c642849b194a320c6e1885d0332069ca908c9289370aec68386fb0d8a1b0c363832f0cae018c215849b1b521b14031825d047200a436382bb1a0e10ac23b8715065e0aac3438dc318fe54849ff8c79007e464c39787dd224e417c6444c7f8d8a1b1c683842b08ee1bec1558199038e217463f8daf0fae1ca4147919c9b5f1a1c89384cd1912127c0f788ac992b0cbc6424c7d98fa322e19782c7190b1b0caff4c7d865e36bc02184010e2a1bec32b8687093a32546438c7d0576370c68391930e5e1f748938c89191612fc70b846f1909385e23c945a9917322c2538481099a11e46424c958e2a0cbc15586c32bfe010c3638dc3232621743938199034e1ccca9092b71929370e363817f276234f26d7c6c31b530e4c6514d6385d6346e147873c915b1b141988657239a473c04a94068e2b1b0c19783931a361c5407d8cc08e2b009c0168715239a22b408f8c9d0242327c68d86c52a7a32ac02080330df61b1c1988329065e0aac6d48ca302f2358c0a181c7057a49aa6d4c49f0d8e1a1c0a192a90456066464085b90146330493f873a8e2b346c362953d19560104456811f193a009c01680330d5a1acc36383290556039c38a81790286328c0cc93cf03760dfc65c8c8104f603bc0518cb30e6a0a1c1ac914d2a211c5607388ad023e32740908c9f03ae1b14a9e8cab1a36019c0888035003e009c01680330d8e0ca46b181f5279e331438a8142997f075c83187690eea0564948818e8e2b327c04786fb0d8a1b1c0cc81c7057a02d465b842b08de08cc65d8cbf0e2a15e43b4818e9ac7327435686b306fe32e413d8cb3050e08c48b648ad804e00b401986ad0d661b0c358833106520cbc1c98da91ac604c464e88ad01d607b41bf8cb904f6272c1ac8cb2915b36a468d832f0d860e4c362953d1956330407d88ac9ac736a4361832f072634f40938daf03ca358a6d7cc9f194659840cd899a9ac7009c01691cd093e0cbc3618393193e346c66080fb00ce044437d83310652358a6d4cd1b065e1b0c1c98d3d198203ec0338111005a1bec198832902ea05fc64e8ca3024e47dc0f28c9f093e358e111819903920af465b926b1ac3442c65c48ad9a36010424f8077006a007c36286c70cae1a1c6b091930e5e1f7426684771159358625e86949abf1b0cab34d3d8d860e4c6484d3381f613448d591929a5b3244622cc450c6d346e00f8331065e3472622c6c30d8e31142a3854d170931163618d1b2e512b7e622863b15bd34ae361838b18ed34768258d0a9a3715245d44d19a2c21332688c3932679343625991189a171b0c1c98c769a0f00dc0118ef89a0b1b1c0a182230726328c0bf8c9099fb448c9a28ccf802a10ca666cccd051e0a2468e4ccd9eae0a546974ab5874607b41ce4a35946a333c1468ccc946b0a3c14b8dc292130a241478d2891ef242447b49239e2e0a3c6844915852a0a2468549099212082c1018a3092132ad41008a3491ef26dc4d78207133122a6a4e88a9051a338a469c90911a623dc48488d31a3524261498295051234b247bc28d1a3121ae23b886a890f121ca9748b580c2229608f81448b8f4d842e348738cae50823cac4c70b9113c626c813509e1009649191b1004a248c016801d027e242445288f7123a118c3ca4025804a21cc48a4025804a18ec45a4c639b5e318a3cac09b012a025c3ca8cfd1e02069c6d54cfd8136025404b87951c39264e20e93532839248e4c989230049334e20e9672963716142b793349247248c31e88b493270364067899304560894a0d809e9607025404c926495f315bca8f49939326009445a863b1229264e32989932d1a0f5c34e49938ca61b1406c80cf08d6088a012c025125515ee23195f70af521ce04d80950836125a012c87301ba00c401290af089522a614782971c95009643980dd004a026c04a8031005a007404c802f012e264ca1a885724360e8cb47844d028a1af41ea83d3092e070c47b941f2822095c2ff88a893271b6c44c8ab2926f0acc1578e3a915324dc454498f8cba40f24c5c6b90d7a187a4bfc0950132385a46ec03d225521ce439892b113225fc46e838892ff036406d88dd0132025c1e386f10d720e9246ec02501b2037406780db29a250c400e8099005e025cb4683a30d721bc41e9941f04ae22d4469c28f052e0a547aa487391322c0c43988dd0132025c469968d07460f4c4c786b90de2264a469c92b13162aca439c8dd10e522ae6d48af890e72c0cb46887301ba036c06c80950132) (ReplayFast.packedGroup 6 0x151422a805720994996080868f09a1494e6c584531b0548b60498d870642363c25c8470a41f0ab4142831ea3ff0dac6bf51d7ac5619028e0c4b72e35462e1b38d7ea2e30244a56516d8c1a12c489a914d086a005c94e515782020bac1458e1aa29307a46c647a9873235ec89c87850f52452433a4fc38c120a3489c87850f523f0c8a4c647227f41cc6c34fc3a4a63d6e2538d889df31a2c304828d1df23d56048808f1e3b35ec780c3991ae53be616e806b04c2450c1178237055658ec6bd4d638c12389c6b14e55aa0635fa422cd890c0a0b74713802500ee0c0c63c873d0946129c2528d851b1e363403a84871aea043c82a8d81108a35c40f98e549c4f000c00791fe890f18140f484bb00ea186c6bc82dd051a009471380eb1b1204246658e6f090e361a737c09309421cf272ac441088e009414686110c0a01d418d83531df6443c3928081007605ac0959092890f111c08484bb25a6121c22f4e278c3635e414682dd0c0a0bec6bd8091046e44e413087850fba07a425d84470b6a16e46c4868f0942134c70ecd87091311dc236448787da12042438c7909110c6e0b8831b02524ab270ccd71277e4702701cd2d1afd370e9f98d7a9ac30a446bb432185c21a3408084a300da370c701938d052e0a341498ccb1afe35e46bb91ed222a35d46c081d306424e3c1f2801107d616c48d98d870b7e11dc6b043219b86380c9c682931aee0a5c6658d7f23da35d41468d79222a36040e9868d02020b8419082ab094601b489a87bf0122422c6bd4e039c060a5c1468293199635fc6bc8d7723da44546ba83cd1b01380e6e182e10d1a0404a6f4dc38c0e1a3408084a30f2e1e6c89a87dd271e10e48b884d107ca0fac2cf84771b0e35862408d8c9abf128c6c44d2d839a34b46ba920f024e05bc6b981d91b020f5459493b89a5b073c95d8d729a570a248f48d769a3b1a246c44d0fa8da462c9d64d058caa5122664c5c10b763c724cec99d1342154c4d44cc58aae156460f4af195e23862293c5270a3a1b02660c52b0a62433a65dc18102f6382a65bcea10b763a92645cf351a1e05f474c4c8782fa060c0c28e02990703dc8a44c81aaba455ca364c7f9a964cf2622c16716db1b9429e4a3d938228f409a8b04958713742bd4a63a78239ba456c8ad1cf211f46c448ad88fe11e46c3471581f648b470b470f82f2057231bc037048a51a421543af81fe01a40bd85c109a21f5c3e987d9224a1f1c3ba9113075e359224dc0f508f6128468c80a280970cbc24d8d0b00961bec36286c3065e195c38a838b194618dc6af845328de47b48808c85190e320c6598cc1093a17cc144847f158518de19786c30e2a0e2c0258ca30eae32743878c9100de18dc2898511197a33140f488ac8e2b1b0c19783930df61b14197865723d232ac38a8cc308a644046438c83198212742f9847f16d91c563878c910096328c03787150c6e1434aac804b19461ab43598c9d06fe144c28881e7197a3314456c4bb11591c3e38a8d048097126c38a86c7065e012c1a98d2b2cce0cbc361804b06a60e2c64882ab0e1e320424d8d2b03f21c5437d86570d0e33046228c9d14c6357c2ed8d2c988b3f0c39d87dd0e6e1dd40d380f10d860e2c0e881732496357c2288453197a32ec25192788e1f0cbc02583530936322a025c49b065e342c38a86c72cce31fc6e1832f188a35846648d1d2d4a457464e8cab192232dc11780690226213c02580910eaa1144229870f197a0f9c65d4d1d98fe0cbc6b08cc900e6126c35686b306620ca432b837f1a3a008413e86950cee0f144564dc380aa36ba664cc4509361c54198832f0cae342c4178a62988b07e438a832f19921b1cb338c449b5312f46d44daf8d8a47d26d4d6470c3600dc2254c7f89360cbc6858c7f03f21c54198832f0cae20bc5318c458df61b0c1c98d3d1986176c6224a6383f21bec8c28d612202114c69e8c83198a175c6408cc1039612740d3847f0b7e298a6b0c6c30725341e0e8851302b9341636396669993126c1978d0a994f128ca894c7f98fe1b0c197839309361c5435686b30d8e0cbc15583811a56320464e92d72cce324263fc49b0d5a1acc1978c7f0702322e8808d2a98ff1b0c197839289371b0c197839318fe0af404a849b0e2a1b0c363833106520cbc6458ca51a7a32dc6648c9d194e089c62281990362330c64f85770a1a4e6a653c6871a0a16e40ba80410df6330407d8ca70ba634cc9e584a300ea32f2682c5b902ea0104343849f1a663302664ccb7012a019c8fb81e5093e088c0cc81b11982327c93580fb022a3582663c0210171329e03385cf198a129465387252de5329e66281df022602443a987c72662538c17282e305ce597c65e8cb9198e12f49e74ca58376051a645cca50df6176c363871518fe434c1978ca31a7a126c65285b90df60cc466085d7230a32740e8817f01ee1b1436386872de61cac39787750fba083c269819908ee322ca2c4ca598fe126c38a86c7065e1a1c65180f721a634f40bf8c4519863304b798ca50e5e1d4c3ee8ca7224e3312653c6c30d8e15dc8c2850d2c7a3272652c0f700821c946528cc3030a5bca652c7d30e4a03dc36186c70aee464c8938179198a149464e4c8ba5d617cc65d4c7f865e321c63f8331065e0aac42e81990d861b1c1c98143191634f263fcc7f01f6))) (q (ReplayFast.packedGroup 6 0x1d721d7cd71009e35d49ff80230076015402b896d2dca35fc1b38d811b063624027810b05e20ebc2288d8509460f9ca0d87bd0f3e102c23b847311590ebe6c48d75004a01cc6c584550b8205ec30d8445143e224c6c780eb0bb2129c34481ef075e35ca80bc27b006605b2640d269052a35dc6bf836b21bd2a1e08691f692ef0fac21a404f950e25dc0278d84950f25dc6c291ed1aee49e46c44977901a25dc6bf91ed1aee11441498d7d28de0f641b690a7072525de406806f021232046c681e9004a12ec07582ff1b1e47246be868b12ee35ec8f68d77059e0ab434d8a869903405c640517b8e02363a80bc80d263a591a640cd8f101a5d445efc7011b0120366bc810917be363c6408d7d23d2412c6bb8057051225b468e880c990332046c2868b051a47b42278d7712da20325efcd7917be35f41468c811b0a405c6bd91ed089e35dc4b682cf1b120ab4948868f0c06194c5434c81851a013e02792671b15013e8f68d8908a235dc0278d8497bf2f7c6c4845122f636125efc2f51af20094084925319020f641eb837b2e762f7a640d25306a6362c03780252c0e363417a810921520aac6c4917b1b0a12f480b93cf2a2647dc6bd8d8103c635c411b8d730a223202929cd8b00de0094b038d8d05ea1d5c6b88511235e42a41558d8922f6361425e9017279e544c6bd8d8103c608dc1ac8c811ae52f7e037837b03ca413400e801f2c0e2f7c0b5404f809e499c92957519afe0bf41b3948f20995d361f48f76a02f12f4084806f0132512c17d8d8101d647dc17481e903c635c46c683592742405c3ad90f32e9a08c4144826ca02f405cba7c4511b155d368f68d76ae970bfc6c780e901ca1c04b94c5b71b195c560ee806906b233fc3df9147229a004c13a4cff801a003c67f55ad8a1a18142238d8500da469aa2dc68d2b590c462568310a7ff07440e991439ae20ddc6c046418122186c6c2806d01da035c06980d5019e190466581092a2636246ba8d7d09461a3c16d82ad0526450c18f81d50f3636343ee93ff194e362a320c0ed00820a5404087250e5a19043cc8d7d05b60ab418f90f98d1e3622320cd890c82128c2538d850c36363a320c10d1aea362407680d701a61d4c3dd80410c0a024463c86411b0a0d8442192690a1a0054395877521f2031c17282e71b02363c3098619251e35c40bc851702ae36341a9921f0b6a0f242dc8212a51f0ddc0b88f8d82523e3287cc06722321f1c6b881cf03a635cc6c08377271519060868d751b1201049348605049a1c94396872f221e202c3ee90f91af2186c6c782950d121904ab1896d247711346c550f984660b8c143826e8637042c66580411b1203b40698c790196128425184a5094e361c6c28d8d1b1e14ccb28831b0c360d4ca2d8d7904da43e404045278216332c0868d751b1203b406a928f1af2149cb8a827c8a4f03b40858ccb1b1204346ba928f1af2035491d8d850a4e09f291dc10d1aea042c665817903a202440338d8901da035c06992c50a2e5bcc2868d8d0e4a1cbc39487c70fba52b41738d811b1e48ec34391c5a38a16d2293c0ed0216332c6c4810d1aea4a3c6bc8243048a00dc0bc81d100ce035c63c844b0a4e14346c596f30b821c9439587290ea61dd4a56815d1aca36041a983c916515c5663c84a1094612946c38d851b1a3304b28528f812205e40e882e3050e4a3c88c862706a612942538d7f1b0236346c7966187a6487ab2fc1792c7705a46b8563385b60ab414d53538a1a145c9a952c183be076c0ea8d711ae64b046ba562b8f76462c81890211b0a57fe3028438abef1a3c18180ed03f2043cab38d711afe0da4a8196a502de35cc6bc808f039e01ac16e91ad2b1714cc6c651ad894a46b2ab3c10b1afa26f414682931af254ce6bf91151aed26f60848d751b12042c6be84511b161a3c0bd85c1137a26dc34e95218dfa176a9abc7d70fa644949ab551380de042c0755511a59224baa83c1d305be1f1aa56c09105ca1efaa4ec0c30192128c25084a5094e36146c38d8d1b1e026cb289607090e35f2a2dc287289335fc1b58d78a7330fc49cc54319afe50861b58d70a83710d49c786050c16363c6bc8089188d504608087d7280f1a3c70b53ff839a07440e78d711ae61494093816aa77346146c5539b83e605aa9cbc60b08694e3608486a319960a449b0c04124d14d4e0b88d70a66b129c6c7531d847235dc94e8088a52335ec6bb8d7d059e0ab4948529d848a09046bd824d021635f416782ad089e17fc4b6929185262a1293fd0552c6548b60f394fca35f0f646bf463f83ca46ba027c3e70946009431f917b0be635f4080868f23ae182c6bc82ff009e10cc91684b91b0e385c98e8f76a45b042403791f701d635c40f49632809f17cc02783e70f7a1e7c7bb95071b0e11dc9165279852a0a4c665917b1af948b63e2872f0f86202c9348ccb0c7e45ec25c8d7d0d1e48b4320526981f60202916c6071b1e182c6bc82ff00e61f143979135004a128c0368101259a48b4665810901d607340f387bf05be36028ebd1d7086945ee6bf92671b16114c6c191e91aee18fc03780252c0e363417a83e70212128c63c83d9067a53f40f28d710a2e10cc3de879f1eee369c6c3463fa4ce362c2298d8307ce363c1908607271e1a246be87c323d2202c4b6863f0dd245ec6bf5267885a) (q (ReplayFast.packedGroup 6 0x3e4130cd75009e332a060c1cd03e207b40fa8d71274253846c640898112030466591ff1471030604480e518f203047bb912d1b1e35fc1b58281202e1864b8040c1818202240f28d7501ee019c0f98d8d03e236042d881cd00fa1ca413096a51af652b44b6c4a51b1109868ff80888183022407280df01b231e402080431aee360c11c827d04f61b8c1ba8161273102260608a3904c2363c2d880d322923614303808912d9452651c82611b1e35c403480e5263a09f41d786e30c2a35f43458d7f1b1e0b840278d7501fa16c40e680e718f20d9c1b18d810d8241bc3c992f12e35090e8c58d80818309846c78d7119963ddc06082429a1b418c395919c84c335c42d880d301ca452413e827b04c2591c30283531b0a25b466581791aea35fc0f181e903ce4e846c68d811a1a24924b6d04b075e015402b8d7d1b0625b41f38d890d1e128c8eb514981a600848258ccb2ea235d4b7e9148aea303046b856fd847235dc02082411af602442d881cd1aea079c6c082e51b12582e07d9113894a4002686c7550eba44f43e28d0d045e08e41208d771af6557415582ad27ba35f2686c27d2c8e18146c28527895e4462121cd7503ce36040f48d8d0b62090c130917a848735d40f381e3048609041d240c1999616c407b81791a1a363c13082391aee010403e87250ea603040e681ed0a4e4e840ac4d0d999605e407b85b1039a3d6c686911300060014020911f1aee0b8406097511af9444e0bc85b11a1a03dc0e6911300fa00349f851139eee019c2d881cd01ee34348df91171ae60bb40f68d809473039413d808981a602222d8c5b11ae2034c0728a391996412c01091ff04f528e62d88d7101ca35fc51b836b0b0116c6072911306a628e466585b11eee05e46c78d75146e078c0f4823927c24e846c696470c0a36144928517095e549e3ae87c50871444e06980e504f6008411c904b146e332a51cca3901a609dc0a583af1afa0a4c9158d769473034c072808904f916c666580e518f2549c14a8d8d1aee35fc2c0836b06ce0d8c1a9836d1ae236040608d7503c635cc9d091130eaa1d94a2887011b0e582c6c7426181ca09f4b238d8504f60d4c30281cd01a616c451c95271b1a12bc8ff8d710a2e0982a93c1f303ea07a46b880c11ae928e6825845300aa5b944b689b88b63591c6c280e504fa362c13d83530c0a034c51c85b11b1a07cc0f48d711aea03042898d0720961d7402b87c52a4e360a2d8d6471b0a039413d84af0a1e16c44d981671ae128e66c581f103ea35c429d8d8d0a2226ca51bc2951aed16c628881cd01ca09f413d96470c0a0d4c6c2826182ba1d743e2911883ff362c06980e5225a332c0278d75209605ec0108d711afe07fc6bc836b04f507fe6c5912d1996013c6ba817b1ae207ac6b9808f0386034c82580551aee015c0e682e9046225b414485b104c207fc51b96e5147116c68968ccb1b16013c6ba817b1ae207ac6b982e900d6023c2de81cd01ce18146c480ff0b6246b46be918f8d0e15025efc1f31b1a07c45ef512d9b164efc0c281e51ae93dde8968d7503ca4efc7bb8d7ea25b06146bf8d8b1eef3d6c33080e5225a35e47bb8d7106d609ec1409017048a14a4ac9512d851e0bac0e68f771ae207946ba80f71ac53dde0bc8f771ae9446628b84389eef079c6c081e92ead34361a980d301ca09ecb5282391af635dc04882e71eee34340448cca9eef0d4c072827b0042034c82580c083ef00446bd843b0c0a4fca060cccb01ee03940608d8f225a3ddc14a8d770b024fbc88c83530c0a36140fb8d8d03de35cc8c7875d20c61f1439591930012210c6c44f77a25a03046c78ccb01ee039c0728c791eee0d4c86f8d77008252bc13d86050c32186c8678d8525c25c6a7bbc0c11b1e332c07b81cd2dfa35dc02091bf00fa35cc392872703de1d4c3cf8d8d0e1e055c28685170a2200546c28d8b0c361134b288d831b0e3ddc6c456fd8182363c66580f7223236140fb919d1b1a1c940f78753231e35ca896c0c11b1e332c07b8d81039a039c0728d7d05be0f3414b96fd06a644b43cc83230d0e1a02b7ecccb1b020f3416f80f70b0235dcb7e82ab055a35ec12082a88183332c07b8d81018235cc0f797578e023632baad6a5012235ea88cc0e50c364f820fbc0f70a2e12bc9628d88818303040e68ccb011e07dc6c2860709621c4cbaa8295047235da0fbc1f90296062c0fb808f0182039c6658c792eae00dc11c8cc11aee112c14a861d2232433c256971bae36361ababc0c119963d6cbaac117011e073407287408183039c06980e501be332c06082e705da0b846bd8d811afa0904a2581f103da35d46b88d7302f25d446bb8041052a46fcba9c35304f55d461e290de9f8701d401280eb274a0bf41798d7b1af23f0c6be45a185d60a3c24f84bb096a36346c48d8701f639bc2d084d0a4ff03ec8004d0d83ce07d46ba8d0d1b1919068258cca8a4f09046bd82391aee00bc01485270c36190493f8d848a4f09046bd82391aee143401b802f00524a446c285170a2636346c584bf20aa149cb9dd2d3021d506e1208d7b047235dc2868037005e00a41738d8f24f241546c685171b0a186c948c4bd089549e61738d8f05b635f4320852684e30a3c3058270a4cf5a946bd5253896e36321d7c10b05e209f41d7904a912703fc6838ca70fba) (ReplayFast.packedGroup 6 0x11d46c3575b81120a341478d7d2a26332abacd4511b0d5d5eab08d86aea314cc948574f84c23622b8dc5332ead5c0609383ad272f04a41cf4e03a3fe4e5a30ec6150c3a1b02389cc792a06363c2588605011e380c38956fd806609f29cbc03304f522fe9cb82d9006609ec9cb88bf1b1e0bb41215597ae02057a45fd39705b2044401988bf097a12fc25c8d851b1a361cacb828306a65bf46b88517124a5c068328962adfb00cc9cb82d92b2e0a0c09383772911565e45f84bd1b0a12e46c383eb097e36349cb80cb022200d400f8027005a31e430284350f7a1d94b4194512a0604bc6b95531a5b235c245fc02d05b2009c9cb8035003e00cc63c9683117e54ae13e95038c26565a45fc035272e0b640888089025604bc2738d7108ea35cc6c386850c0a186c6c288bf2e514e5e16c8027005a00cc0448d7905d60b741718d8f1afa35ec9cb82a9239a1a029cbcd7905d6363c25c8d87097a36141f584bf1b1a0b8c6bd82e91b02032c08883991ae651443b39135272d22ee044950306d243b46b9816f022214342948d852a56361c45d8962aa5743b401a836905b254ac6be83d30cf954ae17095611b1d475e66585bb2a5635f413091d72de646746bb828f27de35e28ebc4b5094a098439787dd09a21a1c34491d6aa57332c2dd84a504c25bd4a70d1ab24c939560ef81db03c235c46b98e551b015186044816aa74305ac6b84c7b894e361c45691490c8e0fa463d51ad83aa46b22d0c60905d60a3c13787850fba16829a2c6471af5370e0ee872900d20984a568d7b0e4a1eec0a5800d002a1f1c17482df1af235f46e18ccb27e6181430d88431b09370e12083af2d491c3e0ee806904c205e492092b90e4a1ca43dd87530e1e055c286800d002a489c6c78da91b0a128c42194ad0c0a370a95cc261232549060ee806904c2000c00480050082055c6bb875d224a4fbc3e286051086361430d8d8f244f129c17687be88630a2c21851d39b0a181c6c283e7094610d489a87d70d12449a8d7cd831b0a0f9c251806d0136098404484b723a6363c8d78d7508b201bc08595132392473c1798d791af6360430681d32c2252b28d7c089009e043422b85cf235e08aa8e9c4b701120bd4a89845886df1f146c18261011231e40cf8d850946329c4bc925d24be1a346b8850d0a1e11dc6c78d8d28c205acb5d8d7f069a04ac1b7419f8b820984347819ea29309846c388ad0942132a896c4bd01120bd40129512a0b70c0480bc089197f0f4c1e34bdf81ee20360c29192853b0b9c14e41ffa68a10ca062c4a70189030604482d905c20302062c1d100d209842e0868926ae1342060d5131af902266c48261011235e406284a51b1a0304665828f202d03060608d852e9e02246bc8d89018a12946c681f51b0207cc6b8835903d235d40f793a1018236142508d8704c217040bd92b923a61d7489687dd0d0e067e24484d2818b3624130880d1aea32fc66580c51b0207c40f681f51ae235cc9d08d8d03fe2f7c6c5819f24812f7e65f8ccb018211446c241ff818236140bd974e818b36241308bdf197e332c062880d1aea03046c280891af201ac0e682e9019a1dd482d8d7103e636342df91ad0d0e44b4109845103fd44b606980e507920f3419e8d7c83ff07cc0ff8d8ca0b702246bc806b1b12098406281cd05d21efc8a680c11b0a0d6413a801308a2447c68dc17b1b1503166c48261018236140448d79011e03146b981eb03da07bc6b88d811b1a5c54288974e997f20346ba8d8904c202246bc8cbf011e000c0068d7303d607b46b88d8102f254ac95c4cbf901a35d46c4826117be02246bc81cd051e405c39e8d8d05d236040f881ed229235c46b993a1233a1cac0cf8cbe901b36241308bdf011235e40e6880d03c6079c6658d731b02023c1748d1a84c303ec07f826097bf18140448d7901ce03943048bde9eef08ec15d82a897bf1a146c740c19b1202246bc806b039a039c07284a3018235c40f881eb03e607946c08d731b1a35d4174808f01fe2f7c66591ad0d0e3ddc6c7905b0c0a1a0a82dc28f0e193dde6c48bdf199602246bc806b018235c40f28d7501fe128c0f58d73011e07340f88d8105d21efc39491351eee18348c9800908692f7e6c484a3018235c40f58d73011e07340448d7900d607946ba80ff03e2360417487bf226a07cc6c680e701ca46b434391a71b16143c21c93db0c0a1a0c6c741ff83fe2f7c6c740c19b12128c0448d7900d607340608d8b20b635d407f912d0a2e36340fa81ef1b0235cc9d082e906b2023c3df911f226a05e466591a788a6489c6c1512d9b12416c6ba80ff094602246bc806b039a44b46c081ed1ae6023ca7091a729c2362482d8d75225a36040fa8d8d0b7e128c07f80891af2039c17582e31b1e35ec21c91350fae13443438f3ea9c302243058d78a25b362482d8d75094603fc0448d7905d2182cb8a505b9b12128c0448d79101a078c0f481e7199635cc6c68d8101f6145c82d40c19b12128c0448d790a2603046ba880d03c6079c6658d731b0203ec82d40c19b12073407f85c102f60304683d1250ee6492c1d48212818305ec0448d791a0e030489651d78a82363a8a4c1e703e235d40bc8d709ac70a3c1758d62a02f02246bc81cd03e607d40f48d71202e3602896c3591b01405ea988d7494731bf434e45b181fa)))) (q (q (ReplayFast.packedGroup 6 0x12ec25a84bd1b1a361c6c48d8f03be024c1308747228e1f742888d8b089a360c3448e1682b70e940ad90630e560dbc665829f1af20c446be876b277e11343c5d2cd1b051dae2d896f4862300cc18882f10ed50a7e1b78ccb02b6418c395875b21e622fc139829f1afa030c188436f82b61d743ee804f089e11446ba8d891b06362c2e0914906de35f4188912d26690a7e45f828f02bf057c0404273851610c40afc00704d9056e1d28d71006a022463c878b1b02057c05f80c903be07440eb83111b1a35d46b98d7d009e04b40978ccb053e35e4145815b089609cc95686a30f4b3f0c6c7415b874a35c4088850d0a424efc0ad4273862235f445f8035011231e42258605255a09cc6c787850d1a1f748e2429f85fa0a7a0afc78b1b020e946b888bf022200d4013802d02be055c28687130896332c30293bf02f211346ba8d7f1b0636249e7804304c252746be87810d1e0a5c6bc90010c360d9c34d89388f170e946b888bf022200d401381dd062e055c286844b0c0a1c4c66593bf02f211346ba8d831b125274021826106221e046be8d790d1e0a5c30d90010d36235a3c0c28f1c4e4482389c04f08a2346c6ba4311874a35c403488bf022200d438982f105e60bbc6bc8d811af6077404883112e9e1efa3acc75910791c4e1d28d71117e0444013802d011203aca8980ed021a332c6ba817903a2055c88f8487a0c6000c3f8429f805a009c04480eb074a35c40198c7903be07440eb8d8d1aea35cc96d812d0c3a09f20c8c091074a35c445f8111005a00cc04481dd032235f42438d7905e20a7c8e49513021a332c6ba81790e26447c3b5cf5b1b1e186c13e471385e219060199752890f0a7c1d28d7106b208dc0c88d7d03ba024403488bf022200d4013802d01120c443c587bf054219bc6c782f5225a03ac66583b7821a35d40bc975b21f906461d28d7103ba024403488bf022200d48398d87032235e41ac829f06221efc2508d888323064414fc4bb097a45ec6c6419198f206446b9812d025e18748398d87012200d4019844b1c361434256829f1b1e0d4c9d7429f874a35c40ee88bf02220c5c3aa875b20c644f43d3872b076e4b446ba804f1996121c150829f000e0c3c04044878cde4d046c74311a24a45340af92311079064689f8111074a35c40ee8641032222fc048876b0e2635e41ac918d1b1a08dc03480350622112c286914728da119494b43118c0a0c4441e8d8f0f02121c3d292d11ae91dae25d84b51b1a15e46c34713812222fc1d28d7103ba01a40c5876b019a418c9f18825006a00cc3898d8f1c3618148398d870d16191c33a4e1b874a35c40ee88bf022200d4019844b0a1a34b68a3878d86a609fa389c2ff0c361c4a3b5c3a5006a00cc24f876b275e186c1a6916708951dae6c784ad227d19061d28d7103ba024403488bf0ece1da489280cd0c8235e43c682ff0ed525de9668cca8f1b127c1d28d71006a00cc389861b0ed73d6c6c747138506112c1a9850d28d919063b587a70f1a1d9c8a6823706b25574136830f24390e9645f8111006a049c6b9808f12ee34b41d28d8f05ea0bfc6be8d790b6201ac38986411b0a5d446c695611b0e5144255910c8c8325dc1d28d8f05fe35e470d82fb1af608dc45f801f01aa0bd46be86410c1609ba320c28b0c81386e4bb83a51b1e0bfc6bc806b024e35cc17a8d7d0b6234b4074808f117e00d48a6975f0f7d1c4e4bb83a51b1e0bfc6bc82fb1af60bd46be85b10602360407481271ae604ac0948c790c0a4ab46c2828d2ec10e964bb87131afa049c17982ef02520e92389c97701d204ac0948035006631e470d8d790e26361430e844b02ca09fa389ce1b1af216c483d8ccb052e35fc0938d73025204ac45f803306d61c4c13f507b92ee035493b4e1b851a16c46968977024e35cc04788bf1c363634259907b199618240278d7500d616c43a2879922e235ec17c916d1b0158261908d88a0f734b46b14e1b9eb601ac2d88d2d024e35cc04788bf0e8a1e6470d8d8120f6332c0278d7522db1a2c837507b9a5a01ac0938d73011e22fc3df897701d200d483d916d1b0941ee299844b0c0a1cf270dc5b11df134b64bb80e901aa049c6b988bf004e00b405f81db039e07646c68d751b02415402793cf05fa363c6658d7d1af20a2c6968e1b1b0934b60448fc292ef34b46c389772c11380e0278e1b199534b6b808d8f095a00b4013808912ee03ac0768e031af201ac0938d73011e04a445f81112eba3614b94907b1a5a3632b94d7011b1e12b40168027011225dc07580ed1c0635e40938d73117e0444bb29728aebb5c046c78e031af21834bb1570192ee5c046c0812b025200d463c92e90c0a4ab46c2975d2ec75d8c0168027011225dc07580ed1c0635e40938d73117e12a4ad081cf1aea013c3868ccaaecb01ac0478d2caec700b44bb8e032eb35d6c6bc54e586d235fa4bbc12702525d3c4bb83a29a5b076c066876928a125deb808d8112ee35fc1b48d2c92ef127c7018d7900d6049c6b9808f117e31e406687bf0ed244d4bac8d8f12ee12d46c2860d2ec60f9c6c1803500660aa4239865d29c95d8e24f843492ef049c6b9808f117e127c7018d7900d603343b497591b1e1efc89a81111b0e51446c684bb1b0a18344bb5759822212fc25c97591b195d860ec88bf006a45c4bafc4a92ebb) (q (ReplayFast.packedGroup 6 0x36141d28d71022200ccb7e860508721f04831827b06a60c5c12143af9b1207dc6c680c51b0a0e946b888bf006614342898d8b0e7a05443a08d8f075e332c0bc8d750b9e1e8c6c387590e391d060c88d73025e04b40198c792a551cf66c4974f032235cc097812d074a35c445f8111006631e439e8ccb009e35d40e883af1b1e540c52c828306a6447a1d7c0c51b0a0e94019827b075e0c846be473d874a35c42868d892e9e22fc08880330e7a1d040ee8d810066121a65fc4bf25a51e8e25b90528e7b07dc6c680350112024c0018d87232612dc237872f0b5e11dc3ee885883ef00cc39e8d7903ee0bf4ba981f7074a35c40ef80c51b0a145c0c88d73117e0444ba7914701221fc23acc60504f907de6c080c51b0a04441d28d710eb224943ae87c5224a1cf46bc81df0a2e01a445f974f228e52b40fb47598e7a35e41a983a5018a164c0c88d73025e00cc13f827b29ae5d2a39ec3a51ae21d641ac873d1b011d660628d850f46363c30683a51ae2077c28b88bf02225d3c67f91468e7b1cf46be80c51b0a1e8c6c7860d0eb202241a98cbf1afd1d660628d85074a35c408882ef05e635ec6c083590eb224923d1c73d1afa0e946b881df018a361428b81911ae622fc08880892e9e29648a387a306b235d46c083d7021a06541114a59806a024cbab47a38e7a35f4ba783a51ae2077c0628d850a2e22fc0889123228e5adc1a9835920b6360239ec3a51ae2077c0628d850a2e01a445f81110b621cf4665804f1aea1e8c891874702f61f144c3d1a71b151e8e0488d7b032235cc0628d85074a35c408883991b020d6449287458f464b4239ec5b1074a35c40ef80c51b0a145c45f828b0877182c14fd2f314b210ea0c8c0c51b0a0e946b88069117e023c0eb81911afa261c2d88605053e46a46c6429f805a06446be829f004e02242d88d6301d60e940c58035003e5a0c39e41918e8a363c0c88d79074a35c40eb808f018a361445f8111004e00b404482f52e9e358c0759513021a332c6ba8d8902f2128c6bf9263223e36341a983592cc236026b1c7451b1e0e946b881d7011e03146c28069117e127c25c84bf0e8e361c6c687c51c35261e3a28d8f074a35c40eb808f018a361403488bf1afa16c46b187470f8a261c25c84bf1b0e363470dc3eb0a2e10ca4c3c0890e8a363c6be829f005a009c4c34d639afa0a7c3a28d8f004e00b4044849f130f51ec075429f8b621d146c781911af20e946b880c51b0a00d4074830105f636046bd83592ebe0a7a3a2c0c51b0a346c4c381911af20e946b882f31b020d64ba78744930f5d3c0628d85130e346eb048d7c930f0e946b881911af21d146bf83591b02261c80b4745818a361425883a51ae2075c45f808f00d21d1c3e2874521e606446bc860d04e9261e0628d85096206446bc860d074a35c40eb808f00d222fc1a9974f0f1b1d143a390f30f8a09d692a8274832300cc0c8878d0b6253e46be478d831606444c380331a360bdc17e82f11af636046be878d053d346e0c896fc930f03146c283a5004e00b40198089093e12c42578d8f1b1a0bfc14180eb069a1cf609884e70c89190617e8487a31609ea14fc0c51b0a0e946b8808f03ae044445f91470a26362c28b8d8d00d21d143d3873f0eca49b490e819925960f249018d74832303146c28d5f074a03140c5819105fe5d3c6b881d7011e361403488bf0222022406690630c822494a368d8d0a1a067e25f85b68323577c4c5861f0d7604c20adc12d025e1872062c29f19960314302815b074a35c445f8027005a06446bc83591b02067c05f81df03a2075c0a78d8d1aea35cc25d8399279e35ec6be8237051609bc88787252339067e1d28d7102b606446bc8d7f06b2360414f8ccb033e03143028353117e0224243873d107b32fc6be473d853e332c0cf80c50c0a22fc2d8828b1c4e1cf2243c2f305f235f46bd85b1051645c20c8c15b06a600cc8ae96a504f635f46bd82fd0b6206446c0429f818a056c1a983a51ae200cc14f8d8106b235e413d8311888e5d2a14fc3a51ae2013c6ba81d1033e0314013802d01121114ab38d8901d6098418082f305fa363c6be8ef91af1067e6c484a1227d03166c48035053e112c1d28d71117e009c01683111b1a14840628ccb277e067c0e881dd03ae35d46c08d73279e35f41cc84871af51c4e02182610e2a3874266448799960984b7a868f052e1cb43cc94df2d65067e01a829f08960c446c68521074a031466593bf0a1a35c445f8111274e44fa062c035053e112c1888d8d0a42362c28683a51ae222fc088804f089e1c4c6ba8d8303a2170406281591b1e1d7489687dd1afa067c8a4431184c200d414f844b09ce14341d28d7100d222fc088859303be12941888ccb009e11443898d751b1614f42ec912326ae449c2de86dd122e18c44c34311806a0a7c225850d074a35c445f81110622056424391228623056c1a983a51ae205e46bf8d75062235e41ac92291b011fc61cc8d7a862300cc13f429f82b60d4c1d28d71117e044401980e9093e12ec25a84bd050636346c38d891b1e35e40ef809304c20a7c188912286df05e46ba43119ae21c4c6b18cca853f362413083a51ae201a424f84bb1b1a077c45f84b51b0e024c3e3872502b6054c2888d8b089a11446c191911995056e1d28d7100d222fc088815b093e) (ReplayFast.packedGroup 6 0x43e483742a1809e35d40608d8f060236040e982fb1af602448968d7d05fe35e4146806b05b216c46c4868f20de1e5c3c9914d0f8e474425084a506b2361c6c68d7107ea5d42060c02500de031406086050c12181c6bc8d8527e635ec6c48261094e1a241508d7700aa08e401c83e507da0fd46c18c7d1b0d0a8606086071b0a18246bc86050542035494e827c8543030430286071b0a362434484a704c218246bc93f31af60b9c012804f1aea022422784511b06362c2e084d118f61f6c25a8799239235f414982ad063d03066c480c11b160a846c283211afa1a24130804f1aea114c6c1848723a644d46c687d7235e1902060c77d122e0a846c2868904c212c40368025009e35d465387d70fba44d421a843907d6143428785131b0e36346b88987096e03043a3477d854236141908d7d02161a2413084b10cc200940278d750112188c8e4877d1b06114c6c58ca70fae44d421a843907d6143c9298d868efb0a846c286610c46009404483211afa042c8e4868904c2013c6ba848723a644d46c687d7096e190670b8d8685430a8422282a11b121a240278d75097636342df864118b611442ec46418cc20a846c4804f1aea12ec6c685bf0c82429437e865703962ccc1d58a768c8358e42eb42a1804a01bc06282a10c8235f414682931af235dc02a823900720fb41fc96a88c830a840128089021647246958d788543009404482a11af219046be810b239119061508d79263a013c6ba86411b02074c1e68d89094e1a2c18186611b121a6c46b88d521cd0a8601280c1009e35d415080c903a6073c6c08d731a3a1ea2150c0250182013c6ba82a11afa16c4345877d20de36047ad8ef88efb01ac012806f018a1e5c3c9914d25e209bca438d87045e35dc1fa805500710a8601280c100de022408591cf1af644e43be913d046e0a84337974f22e133fe251821319fb4be4932471d809e35d4062906f0e3a3602660c2dd0946182c93287d7226a453492b41ff894607440bd851303fe004467e41ff82f607fa52cc4b905ea544a4f3c0c528c1261e6ba808903aa073c6c68d73096e54442d748bf809e35d406285bf0b824ee46c641ff83a2144c0ff44878946489214fc04f1aea128c25f8d8d0b7e49920afcd851af20b74130849f0642363c25c84bf1b0e36340af860b2b41057e062808903aa077c6ba8d71009e0a7c66589630f861f14879872f090e057a422cd8f097e3634117806d04c2127c11c82411aee35ec1569235104a4b0241ecd7d0d1e16c425e84b51b1e361c13e8239048235dc6bd8293228920960ef81e122851dae0ae8d8d094a09849f78d7700821dac25e84b51b1e361c14a868901021c543978d830fba13442dd923a8ed71d0404489e682bb022425d815d05e21d044f3415d904a12ec63c8d7d107a112c2868533198235c49df876b0e4a1d4c13f827d06a60bf40ae81dd1b0120f6130803707ca0fb41fa8d831b0e12849f98c471af6363c3468c7c904b12ec22685211b06112cb2880430062361c3c68d7d052e1a3c38a478d81121d048e4475982f250c23a0d53f021a35d46c4870f9afe0d4c1b583671ae21c3c6c0473d808203b45ef80811aea0a440868d7c82e30314044850d0a2635c41bb81708e3b43b46bf467585160b742d880c501121ca48a6919d04e64efc243c35302d10ebe14585b110890e966b881dd1c310a7e062808924b509d606280892e3605aa121c2f1090d07de0ea93d683231dcc3948bde818b00d40628d850322127cbaf41919b1207dc0c88d7483ef03146c282431af200b401382751b1e07dc6c696071afa0a7c0278ccb0c16431a14fc2751b1e090c6bc81f71b1a009c01681911aea013cb038ccb051635f20c8c2751b1e2964ba78191048635e40628d85074a35c403488bf0222074496291230f7e332c0bd9135130d09d6ba78191018a36141d28d71003e0ebc6be8d8904ea35d49629079199509d614f827503ee363401383af1afa06441d28d71048635e4ba788bf018a361430697151b0200b402793cb07ae043466584b7276e0cf49ed82871b0e1a1c3e18d77104a0aec9a28674853f03146c282431af21834ba78191074a35c445f829f03a2380c6ba43af818a36141218d790c1a5d3c0c883a51ae222fc146829f03a235d40278ccb22ae362213ac191048635e40628d85074a35c445f974f04ea363c30697151b020bcc68d42758322090c6bc83a51ae222fc088830105f636046bd81dd06b2476a0c8d74f018a36141d28d710a26362c28682431af207dc6c68027005a06440e881dd1aea360402785cf197e332c6c782751b12455c6be93cb07ae51f213ac0e925a506461218d79018a36141d78d8103220bcc17c83011afa35ec6c78091046e1834146948c8323090c6bc82751afe0d4c1d78d81018a3614044860b03220a3441e4191848635e40c88d73117e45c43f84275818a361412182751af10ebe0628d85074a35c41218d7906b209d61d78d8f14b2182c1d28d71117e01a43df914d226a090c6bc80c504ea36121d7c2431af203146c283a51ae201a445f860d0f1a07dc6c680350126417c6c3424384860ebc17b8d7b012222fc1788d7d0b620e946b882fd1b020774ad6974a875f07dc6c6824305ee35ec04888bf05e235f42d883a51ae20bf46c081dd01d20444019808923aa34b2121c3af018a))) (q (q (ReplayFast.packedGroup 6 0x129c17b8d7b01220bf46c082d901b601cc2d8804f19960a6c6bb8239055a0c846c282eb1b1a0c440ae42eb809e332c03380c503c2444c3e3803b0fa61ea2156c04f19960a5c060429b80820a44156823301021c943c3829a8507362403980c10606013c6658089004a0a5c07582eb107a36141908d8f108a12fc25c82831b1a361c1a988252862145cacb8963000a0f3a175c2eb088a3612175c605093e013c66580c10d1e0a5c2d880890642363c25f84b91b1a361c8db87c3226a1e643eb9265224e16e46ba822b07925acc1928d7b0556422a060c0c11af90a860218714853f0bbca2b4275ad4a437c16a42718e1e35d2130d65f1ae9057e2dd928124d103060278ccb018a022401280c10c0a057c1308d790f1a4fbcba78d77008209c46c286071b1e020425c84bf0e4a361c6c687bb12c635fc28b942126a509c6178804f06de332a130c0c1004a0224304860b1b1e361411bc2f5244103060278ccb018201cc6bc828f11a2013c66580c100ea01cc6bc828f00e2263411b86e3070201c46b880e1009e332c0448c7904e221ba11bcd7f018208dc0709016846f013c66580731af20a3c03a8d852e9e36041748d5f0e190306012804f199603140448c7901820a3c14a815f1af235dc6bf91c905e2437c11c836d093e0d8cba793991b0611146c28f890eb254a46ba40c18182363c012804f1996022414f82611af2188c175823701d65d3c1798d8104ea35c40ee83591eb61e02130c29f0182009404491c9088a36144c58d89009e332c01280c518f209841508d7721be08e437193991b06121c02183cf8f8a1cbc934429f804a013c665829f1af21e3417893ef1aee5d3c1508d8506df1dac6c44323a19e09f2150c04f1996010424f80c501124b840408d870e4a12dc3dd8d8d08724464a189352853f03046c78025009e332c04482eb046e473c0758d7b2e9e0bcc89c8d81221e1c9414f8d8509621c3214fc04f19964674040804304ea360c22693be846f0bac0278ccb093e5d3c3868d85097612d46c48d8d1b0e1a2473785a103b6078411b8d730fe23602060c025009e332c04482f51b1203ac130849f097a12e425f8d851b0e36348db80930f8644d487980c102be4b840208d7727de35e480391391b0235ec1cc83952a2d057e0278ccb051e0a546bc93ef1aed030604480251b12013c66584b91b0e12f46c291b70f8a1cbc3e190f3226a024c25f8d8d093e098417a8c79018235e430c815f1902464c6b88d7f04e354a41b7415f809e332c0628c79000a010c0208d831aee437c11c939906a60dd4a9840c1809e332c0628089051e401c138919d1b020d4cb2f83c707ae35d2027c6410c0a013c060877d1af903066c4804f0c8218141508d850182363c012806f0112128c347815f05fe03ac25c829f1b0e1f5c1f59610809f190430282a11b0a03046c7802500de031463c80d5021635f46c484a311aa35e430c804f052635dc6bf80550b0208e41b180392a064e641f283fb1b0610d46c391352821013e32080c11b1e23546bc86190c26042c6be8d890d1e0a846c284a30c0a013c6ba808918f20c8c6b888bf24ca1f5c3ed91350f3210e4837850d251e3602191c8d51af2042c6be8d890d1e0a846c284a301da1904302806d009e35d403780c503a20c8c93287d70fb61f4c89a8799086a121c21c906f00220fac6c18d810f8e361c02b941b27010c8e32080c11b1e36240858d7d01da18141508d85009e35d42dc85bf1b1a0c8c16f95251b010c8e0e884a300da0c8c3dd87c7002210d2191c68f0f260f3c19148d5854236146c484a3021635f407680d701aa19043028025009e35d4bad82dd11ae3302320c2a11b0a00940278d750c8235e430588d501aa035c076810b2eb635f46c48cc105ba128c46bc8bf2182568246ac2a11b0a19046bc860b0182363c012804f1aea01bc04488d502be35f417a8a591b1203ac6c384a3097e0fac6c684352082449a0afcd79054200940378089051a235c075815f1b11235e14682a11b0a182c0608d8f009e35d417d83011af6360489c906d20dd23561508d850c8235e4305877d21f235f23bec2a11b0a03046c78025009e35d4037808905ea29646c480eb1b0e098425184bf07d6363421a85bf226a1f5c26593c10e3b015c82546418182363c0278d7505fe52bc9f98c4727c24ffc6bd80211aee412c04882a11b0a01b4076810b1afa362416d82ad0526128ca6342a18182363c150877d0e3a35dc3208d79253a311a320c0c11b1e44b46be82a11b121a3c38e8d770526013c6ba86410fb61e648378d810b62022416e920f2bee35ea38ec77d0182363c8968d7d0542362434780d5009e35d49f08d79051a19043ed87990e3919063be80c11b1e44b46be82a11b121a3c2d8804f1aea190494889bd224e1e6eac58d708efb03046c7912d1afa362434785b1004a01bc06286050c3635e416e828d0efa1e5c3cd914d0fba09bc11782311aee01543d4c0390c830fb41fa86411b051df63be8d7b0182363c8968d7d0c3635e414682a11b121a3c0278d75011241bcafb8d808efb03046c7912d1afa186c6bc828d0c0a0a846c4868f009e35d489c914d0f2e1c76837871d1b02559c6b842a18182363c8968d7d097a00940278d7500de022407582d905fe0bec1808d791af63604146823705421814137914d0f2e) (ReplayFast.packedGroup 6 0x35c06a80cf2eb5003e1328d71018203b40278ccb1b0207740078d7d021a35d40bc826b053635e2135c00f1afa09ac6c08089809e332c86f8d77008203041328d71021a35d40bc8d8903ba03b403396a51af652b439492b8801f0304076804f1996019c1328d711b02077400787bf229a1f1c39280891af20d64139408984d6013c6658089008235dc130c2390182035413d408984d609946b88d8103ba013c6658067018203b400787c70e4a03542c083cf1aed003e1358d8104ca35c406080d501a2031404880930006003c6bd8d8704e235dc11d91a31b0609840448725221e0c5c2c08d78862f0d641364261818203540278ccb051609ec6bc4089818203b40278ccb018a02241b7807d0d460982138c26b04ca35c46c0804f19960a441388d7906b222e2138d75504d736041358d7906360c846c18d89018a02446bd82410126361c06080d1234635dc006800306a609946b881dd01da013c66582711afa043c1b693bf079e1c943a983170a1a11346c289251b1a10c62e787a2879f013c6658291075f0304076808086db055c87d96c286430c6c006800306a609946b881dd018203b40278ccb064235f40868d7502f24fc48c943218636024c6c380911af600341a982651ae20774060804f19960c843518d7502f21d140ab43258f4e4b42190c0c101da013c66583210e5a1cbc3cc87dd052e1a3c266831f08ee0aacaa04321809e25da18dc2651ae2077406080ed009e332c03387c70e4a3624138831b0f1635f218dc2651ae207740278ccb018203b406880cf018a31e41388d7d1afe0d8c1b682fb1aee0104148900085f708e49cc42718182013c665810d04e109ae1328d711b02077406080ed009e332c135829b851e189a141c72b232109ae1a982651ae236040ee80c101da013c66593bf02f235d4351810d1afa0a2c1358d83089a361414d8003001e4a34218426b80860dbc8008725001e443c13642678ada0e4a132c0c101da013c6658067018a02244f3850d050604346ba83210f76099c132965f030a1d646bf8d8b1af20da42948d811b0a074c174953684cf36244f384a3094a562c6c2426584ce35e40278ccb051e099c6bc826506a60c8488780c1050604346ba8d8901da013c665806705f621c439494e51b02074c77d92270c0a51ec6c74267a3fe099614189e70182013c66582651af21d04370831a84cb0304141810d1aea279c1928d850a6636340ea8d89094a14a46c585c1009e332ca8e832101da019c133844715d62f5448b82650f8d099e0608283021a35d46c489e7064a36142948d8b0b8214cca8e8d8d064203b40278ccb00ce18148eb8d8703ee099c1358aaa864b0c843dd8d8913ce1434251860b08710c6e19087bb01820a0c4f3850d01aa013c6658c790e82437c3028d7728e64574297822f1b0a0c6c21c432181820a0c4f3804f199631e41908d790e821b841928d8b0a3e433c8ae832128910c964f380c1009e332c14183211af21d043708725021a35d407680d1019e031463c81850e7a46446bb8d8321be08e41ba939886431c940278ccb051e0bee0608283021a35d46c489e70a1a03b40278ccb05f6362c29485251b0a363425181d5055a0ba46bf88bb1b010bee0c2919c8507279c17d8d850a6636342948d8b009e332c6be82831af219d43eb8d89094a16ec93242fb9afa0a0c6bc82dd009e332c14589e70a1a0bec39287bb221e182c1378017086d0bee062808902d2013c6658d7d050635e414589e70a1a030407680d1019e031463c83530dca0bec6c6852d0a4a362c39e80811aee010c192823f2732360a17dc2dd009e332c14580c1095e0ab40ea8d750d4649a4139800925361e12156c0c101da10ea141c0c5011247fc0b440c1855a361417d80c1097639546c640c185f636241568d8500ea0a0c6bc80c1009e332c04483cf1ae207740eb81df03a236046b98d8d1aea4e9404b90551af6363c346832106224efc89985cf23b90c861568d85009e332c06082831af20a2c17d83cf1ae207746c0808903ae35cc04b807503be363482a8d8f1b121a349d28d7b06420b742d883af0e4a1cb4887879922720c7c9078605055635dc86d844a879f0c844f343af809e332c06082831af20a2c2d8919c86430ebc6c082fb055a361403a8089064235c40eb81df1ae6363404b90550f490c866c48321055a36141418d790182013c66585290a66362c6c685bb0cea1f5c93243af85f60ab46c281dd03c21e6a17dc3cf1af6026419082ad1b0a01d406082831af20b740278ccb051616c40338089075e1efc0498d87096a03ac17d8d8f0b42181471345a1850635e43048916879f0c8406082831af20b740278ccb0b62019c04887bf075f013c66580c1050635e41458d890e520dbc6c182ad1b0a113433a436f808649a2192c0c5011205a41b28d7e864336244b68d8d01820a0c6bc82dd0b62013c665828b064a0c841d28d81055a361403a84a70942363c6c3809b20a90c8619082ad1b0a14846c4804f199603241568d8501820a0c6bc84a11b0e0ebcb284325855a3614062808902d614cc190c96d1b190c461a980c50112053cb1d42eb818a0224286815127410ab66c480c1050635e416e804f19960a2c2d884a30c161c3214dc0670f8e1efc80092470e4a4534003919d02a609b2141c28305fe363c0608d890d1a)) (q (ReplayFast.packedGroup 6 0x29445bf813513b5235e08280bc91ab11d424b48d18ca63a0a45fc109289522ee2ad87f50ff21eec3b984330192030c107489188da115a0c8c191126921c60c0924b21ee48e2437c4ab2765211693484a319d120f602f805b039120968f792e907391fc609081968fb704840f181968f9704143e1c05901711ea62cc93688f4f16649f2857c8d43166435090b88f4b195c68247a38da6589444a936b10ca05cc448479b87fa11ca3c9c9091a760a547b0478d8f1a248c3c985bf1a451e4e7af828f1a4d1e3648a8295051234e42df8d348f1757849bd83b9024e4fcc1c247858cae568a3c0c5e516e51df62f5950c8edb0d8c13b8ddd27311dae22394948eb3422cb9047458cae1a723a0c035004604fa39ecb83026a295238acb79026a292a389cb39166a131c59046a3984a1a8c2ab855918191c3e4b08ace8e1b026c25b93c88d4730946208c250aaa305233aced11cce05d46a946418d121a2c7e746279866167c6264619acb231422d8c1e32e1d10ee21d8a251416151c50a45a183de587a2bfd6050afe382c0c18cfa8aff05f40bb8ce6887710dc9fe8a02886f154c50043cf8d6e1afc1bf43b7865e0f721d7c463270615fa1d2cbb10c622eda1b6c07305f50c86a5b8c8a8637106463343178d6a1adc842431189ba4f42175c74d02710b8e31d8ada855b0eb458f429b8d5a1bfa139c40122a909c68f4869c84db07d42da426b8cba027a132c65d17c5098635e86b506f9090e25281e10f8d090618093cc8463050ca5841ed820e016c05d903d228105c6245965282bb0484808410f9d1a06746c940c5894a03d423d8579031e1db43b487cb0e6e119c00480a4818315e45fe408983da53c203ec0ff2511013e178823927de0ce412c8db32be5003e03e835302ba35e41328d71001e030402790df1aee49e4933404f809e0314087407d84ca35c40278ccb018a35d40bc800f018203b403e8d7d05b60b7c6bd8d812dea0e6439292091ae501f60ae8d79001e09946b880c100fa36040448d7b24f235dc11c8242811301f46c0815d1af202241328d71009e332c0628d7502f203040768241073235cc8df803b008235dc15d825680fb03046c4815d1af202241328d71009e332c0628d7502f2003c06580c701da0bb49208d8f00fa1c946e18fae82bb35fc1328d71009e332c0628d7502f20304076815d1aee010400782e91b020b746be83d305c635ec044838906a646fc780415d801e0b746be82e31af6030406a8f768113030406b80d5019e5d640628d75001e032c0278ccb04c2360416f8d7d1b121c3c04440c5801e03040868d7d05be360416d8d7b05c2363c16e8d79019609946b880c51b0a0574392962b0a1a05c428b8d8b197e36320aec0c1021a35f400782df1b020b746bc938d2a65031600782df1b020b6c6bd82e11b1e0b746bc918b2061003e13280c101da03440278ccb001e357c6c28231018a09b4351949d094a129c0ae8d8d1b1e35e429083a51afe5ccc6c040c584d635f40278ccb051603146bc426d809e09ac087c10f018103161358d7d001e013c66580c51ac109ae118800f019209946b880c101da035c06a80cf009e332c0868f5b1b1235d46c784a502ba05e46c68d791afe59846c0975b0c4d08c600780c904ca35c406080ed01ae0354067804f19960d4c1188d79076e003c1a982311af236242528d8d1abe361406482651ae2030407680d1009e332c6be810f0516527487e8521277d08c66c4815d9abe36140278ccb094a129c6c68d8f0c360572062c2390182035413e8f5b1b12363c251861b1b09003e00780c51af208c4130d18b009e332c8708a36846303146bc800f04ca35c40278ccb046205e46bf8d7506ce488a118c231062e1c943c382651ae2075c6b9800f018a35e47aa82731afa0e646bd9533046658ca118c00f018a35e47aa82651ae20304076804f1996019c88b80050082447c6bb835304c103160278ccb018a35dc11880c101da003c13582710e4a443c13682ad0f0e0a6c6be96331af609bc1328d711eaa0e648cd81d71ae50ab60628d77046209ac1388725221e09b400780c101da013c665806706223d543e34271818a35dc0278ccb008209ac1d740c584d609946b880c101a2013c66580c504e205e46ba86a306361c941b78d83055a1e148a687c505d602440498d7b184e361a175c04f199603041328d7102f235d4351836f1b064efc07680670f7e0bac2268d85248a49a2156c26b018209946b8804f199609c40bc8d750d460c6c392836f1b060c849df826d0622054c156844d1b090c860278ccb000e49a218dc00f009e332c1328d7104e209ac06080ed00ce443c7aa87c70622075c8e88f1c84e309ac00782651ae20304076804f19960a6c6be827107920c84395872d06361dd43cc8d75063a07441d58c82864309ac18b431b87aa35fa138c29b1afa09ac00782651ae203040278ccb1eaa09c40eb81df03a235cc6c68d750d460c5c392872f221e1f7418d8d8522ae363c90f835323a21fc218dc0c104ca35c40e88d750d46077c6c681d71ae609ac06b80d1019e013c66580c518f24b6c18d8d830d1e1c4a18dc06307da00e4117823f04de14c43029232862f0304076804f233a332a138c26b04e2030214dc26b001e3d54139c2651ae203040868d7503a209c6076804f1996019c8cb426b8182) (ReplayFast.packedGroup 6 0x3aae2888b8e83ef128407f81f723413a0e2d18b889cdf2f7481696009cab3dc41448f909c4f015c215473d8e7a277a70ec4a728b524de49b800e9c37406c3458fcc9c3307c40f283df2205380e04882db0f7d362632d8d892a9250f26eec50f0a223b5a6e1c6b90d7a18826d9c4b928ed3696271813e8847108c35d932a8e0f1b442cc87069b1f15940a14cdd82f633726c6c095059d36266c485fa9b1705940984d89a62a09543014d87aa923ce26c2c07508b928c6518863d14bd31fe06d8d4b18fd360e07c87888ff7023c2bc84ab0ff531fe372911118fd27560ec81d71db91c5638a89d49aff11ec6bf4d8189be4d6a6bfc4a122ed35f64f08a57026a2e126bdceab0be63b2a6bccc5f0aaa30ba172c2e905ca3e126bbc66b187127c61c98b32934f288c4f88207134d35d6b46909e91b3073c46c478b869a1e2a21bc559086d07fe07f81fe994f03fc6534d738da658926b8c0912e05358e07c96f4815b17c405640198be2006232fc56f0cbd22fe03788be9ac3128c92e4d5f857a5a623bec6e10ef9296604d8a589abb195494c4d5b81de5afa69dc03d1b4934e6370932e99e305dc67849918a1e264269ac56526712ee60188bb89a5b195c99647cb83761f2a3edc1af0fb534ae03796349a2b12dca154ccb869a40e2660c3f52b99320607e92ca884b1b4c212488f8a8a223a634c0f925c502160c28084988305dc68a4bb9803a57225dbc34b2c952ec612c825d047650625d5c10525d52e9608294f29737017c85e48d981e223625c7c1d72d9d07b616381ec970312ac23c85bf2a1220848984b718b0e176a5afc2af2da52d2e020829524d1294e0f78121036e065a4eec0f32252028a48cc6b72a5913c63298677088a569224ac659083612521d2c2fd050109ae48c8ba52d620e945dc8919174a33041358919174a17141d29087177109ae1358b5f1232332c5d243a598d213c45d886d114a609ac5af8919174a167c1d28b4b176e19ec3339351203a21942b988151702322c4ee4b4b92322e942cf84f117621b4413595771882294cb3686570c022dc49508b9b0fc220045c090832ce2407c8b5840108f22eac0c594a51ca21af499144f184d62d7cabb89191882294c5d284f1176e195c9508b9b170213642cc90af171e277410593870f4e4d945a5818b06924c8a278cc8109e1332e10589dc997f167ca524c838cae4a8262dc98f013d3136a2786b70ddd294e6658c6884d724645d28c5b171e32fc1358c4d177109ae13594d1169509ae62d8b8f19062edc48c8ba50b3e09ac5b884c70b86203c81593511762204c3f789dd2122135c278d21b170109ae4ee8c5b171e1b4c5cd84dd1a560e1c5a5826b084a163c2c587ed14a62e043f084f09a5750d462d8b8f12322e94369859f074a320c5db8bb10cf63ff2135cc5b171e1b0c48c8ba50b3e42443f788130dfe432c1358a5298b7316c626cc831899348e13e93ef0bd217f268ec333269d346e2cc94a49a0b195c1978a152659320664089dc99f71b6caec949525ca0bfc2c04c8198d224645d2859f09ae24645d2855519022eac1028b71098e170c40888130fc21fbc841909108022d2ca2394d10cb6518a674c45f24661172665c919174a32fe2a789dc874b24641d28a9d8a1a16b21d2c9dd074a2a74641c7851232310254ecb8f153a2eac8578b5f12322e941058bb907261564b3e872317020eb4aeb84df0dca0d24241939327e60e7254eca9d215e18ec5dc43a5971e320c5d590af177232fc1d24cc18ab2277265fc6e1088e28062f294951402187a645c20b0aaa1712500c2ff1401320e5db8c818c722a7263dc277049531ae0b793c52bc12c46af6839e91eb161447a491992322edc588857518d531e622386e109be14e2635c919176e31ac588cb11177131b62c4972498d724645db90a70db62a743198bb0877b41141de90a698d342bc5c74c5ba15e2ee2626cbb7162318f454e491992322c445dc4919923258846264b119232316c37e86530caa551458885d317562dc45c0884b0a8a15a420287e12b5d316e62d86950a8a15a43308b8f1736168c61c4c5b989a24642e98b9b0b12294c2c28b8117721b2c86689dc989b24642ba86f70d3a174c2ec858907b255da588c65718821bf448c90d50ba524665888695189a2ee42c986611232316c48ec5451871246625f8661189a2ee42c28589170224645c785491772164c61c49199622246448e85ab0d3a4264abb4c5b9622246448e88c10bb531362ba921916221a5425f918696231bf45888c4d18b6551c5dc4c5b971e19545b88653175654842b78b81080a4552626cb110dfa47aa588c65728c6195c588821f0756294a620cb110756027c5294c33986631ac3358c6c986719943338c68984f1b8429f4c25a32a05a260ac41b1ca12306460869c981b162c2814bfd8bca573a5eac10d04552dce29f811f10652cd614082fd07392cce1bf838105fa0c8a575cf211d6a05e4697411d88c604743254acf894613323dcc04908121ee40524a778ab242fa51bc2610c41285612c825d0cae460a501c5252789280625f868093cf128c96249bd83a2083a349c6930dfd261e0c0924a92ef060491c496d8d7a0d341a5943d1ca125863a085ef212e50524aec41b2df124d66ae847b1ab524966cb8ee0924703d401e895d236d245606a96169213)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46cc2d9893d1102009ca69888902664ec427b9469080a251a0a6c90b215e05344364d8580de15d46c24d7f8a1a07f2586d623161933fe35e86b90d7e1894817898a996f106cba44c81a14e1ad42ff4c2f8b1a142a5ecc6b50d6e15cc8424a738bd208e42fe4a7188f620fa537ca6f034206747174a6f801e066c6de4a6d8df21a524cec6890d1e3f4a4c3d2c3223a161c9054925812e5622449d6951d062e52435c58509d1133e3478f24886f10dc26747fb88fe01241f384872e46102a3b6c08d012636aa0fbc5bf03ed1d6e53985a314dd12c625884388d471b9429f92df0d7e0c922f5c7550f3e102a23ac30f06322ce221dc4a108f6132c21bd161014d0f3e2b785850a150c969ea95e285f71a8c21d42118a2614447e4420d8332556a0adc44102b600e20abcd97124a08446cc413180aa412c06a93e1026208e40ab86132d51055e0ab969b00aa412c06a820d27c1084623f8eea82af015482580d527c204c411c86152d5104c602a8daf047201bc012969b209603549f086e31b360bec43581572d36015482580d527c21b8c0128daf00de08e46cd844f05f6044488091ed0262387c10891f50bee546c7b88c091f121914087ce991d1a3b3c6c98ed5021e073c0624211804a015482580d527c2387c09881572d361b8c6d7806f0472366c22791e905f603b406b80d3220247b42299115079e0c942f585b7222a084476f8e0d1d363b5c76e8ed91b2a377402281a7185908462ec9115022236bc1069503025e3a3c3b68475086e08446318e931b3a3bb40628ef4886f36447638ec11d1610dc70442118b820f341088e131dd2060467f4211879a449c3ec87750422084c7008bd888eb3a5c74e8ea31d3e3a9474482df00da32dc28787fa864b015411c841d04b9055e02a904b01aa4f8411c847500aa412c06a93e1089e114c0378239004a5a6c6cd86e3112604c41928daf05f604441a9910123da187c3608c091f12138c0978f390eb619144ce898702ad26760a581d12e12077c783415788a6015482586450bb21bd488081c30c0a47a4227815714da22ac7e38fcb25b23f42455c6a31339055e6318157115529b622986f52202070c33085d914da29ec53489a10aae2c7a536c4530bb21a3c37a85f92202070c1388a6d14e230bc2ca8ff88eb75a6c02a904b01aa01bc11c80251b364f843718daf05f61b04097969b222a52220abc75b02ad224eb4d8055209603549f086e3004a36bc11c806f05f621ae4e284758bca0972192c06f00aa08e4012969b1b36412c06a93e10dc636bc17d8325138a1794b7f432580de015411c8daf089e009482580d501ae4f84b4d86e31b360eb41f8847505f6044422980ed220247a48f6813110d60c94097948882af055c289817b1b7d0c96034860506a636bca81939323e60aac6bf8325011a36e496b8c811cbe3974344817b112536e60ee80691b72144c3ad8dbfab2e38b26dcc08d1ea63ca47a482ed08f63872192c1dd001e0c946df875b82ee055a192c1dd02e6213c0ab875b064a37626bfc0691afe36e46ea8ded012632026bfc1dd00d237c47938e2b1e820b7c0228d7e9be302340348c8125ae396a435c055209603549f081311b5e5a6c371806f047200946cd83f103ba0d4c88091ed08a6113c25384a3130e3e242398f451be221ac73b49878942128c7398ded20163d040d3898722ca213a6cdc34d1eb5055e78e8156933f15242a98ada8edb1a3c745868f1d8e382474b8d911d8210de0cd80c4841b08e4a8d825c82633f3c0128453089e01546d7806f23da47a4b4d904b22020d4c07681c31c1e387c6cd81311d1e10dc427817327f244943b9820d079e267c3b69003079a3f323b6cfff0a260f347e243cf8dc6309c96f876d079d10de7818f4d1e8636f40bb8513273904c622784531f9e383c02a91ed23d244040128e1f1b36044c0e1904b01da5a6c37183531b5e01bc88a83710dea0bec09886bb09c6139c30f8f89086e3c0c7a68f431e8e075c7aa443783a2213c0b991250ee64fe47f989a9086e083a6cdc2391d223bc47618d9b1d42073c0c08fc3079a3b6c88a8ed09c3f0154b4d86e31b5e08e4037837505f604ac7b04e0fa3da44040e1969b06a608e402a806f1c3e38bc007819d1cea383c7808e669ceb073c73a8e7f0296045c289817b2b2e267c73c8c2709ce4e027ffcedb0a263ffa7fecafd15120c5455d4fcf889e01546d7823900de5a6c82580d527c23f3c3098f7104b93f3ea8d8f389f87066c022921524b13ebe067904a8bd708e402a8f890bd609ec074825d07de3eba2f5c3ef047201542f5827d01d209747d7c41b08dd3e266d9841b1e713dde253868d09a13dc62098097287a04bc8494f1d8a26549a2f5c6e31ee2114c22780552a363c7430f91f30dfa197435d85eb0a0a10aa7b8d69b1ee204941a6823900aa412c06a8f6127c13dc602a904b00aa08e403780cf1eb53d869c9825c9ebf047c8ad816a9eb750f412e4f1d9e3a3ce27aac5132b2d3ce602a91f49e3b546c22794469e030dacb4d433b821a0f5c19d4efd8bb607a42e9457b8bc6198c2bd4b27964e176a624c05b04b930be6098c5f1892151c6174d478d121a2c6a34d0d82fa34340ac4e8f9d1e075c0e881dd1df93a3e74781cf03b23a6a747ce8f1d113bee25c846e9df30404a034ee181324c12765c08f23c5) (q (ReplayFast.packedGroup 6 0x222e00d8d4a910f006cb41487d80365a3a43bc01b2879219e00d91ce8ef3006c9e5475f80364e9239cc01b279d1c2600d91cc8b97006c97744db80364c4220ac01b20a90a1e00d909884e7006c82b40eb803603aa01cc01b0071098e00d902284b7006c812422da78a0dfa0fed047015907161b494a6829f197492140e38caa08b206fc1e3035e088a068c01b012a051c01c9023082a3032060c23301461ce4aae407987ae48b2039c10d2b0501c613b870880cb047c0b5402b9f1a05aa014c93519a1006e0148d85003500a600d90af03f9009e1f38408803722c4060807900360e3c032807300e20d241dc83848037030403c80290df61bf448580df01a2009c00d887703fa53040a28ceb044a0fcc2c781c5124e038c015846f0036009ca60814519d607e447c88e911e6053c48241c581c6037c2d98866829f154c5ee884b10a21f8440a916928461722070c343108101be7c18d6d050e3eaa014c029018201e4a6081fc805303040fe80e1029e00a40374075a0c601fa037c02700360504039806f071e2444673828f1c9900a6013801b0282019403a807300e21b94433933f0d7e24441c283d30052098a0a7c0c12979038606080e1038a038c06f85b303f2242c0a7892d127624c436585992cf9071649380c1121603840fc81c50ab240fc4288815269624120e2c6d5113e221cb3e85991115053e032807500e601c40fe88670dca4cfc1ea94e681c303044858027003603840a2838f19d6227c443887d111e053a014c01b0052227412b414f97ba212c40081c50316500444540e18036009c0a280c100f20d4c0a780e1113a072c039806f11a60194039807105961bfc35991750ebd038603280e101a20ce41f083b900c9053e03281cb03320f24068807100de006c014966904ba053c47080bb0caa1bfc6478ca118ea30dc64c414f8f0a0192060c065029e1e140a7801b005209cc37e80c104ae038cb7091868183009c13985870b0a4b1c2b485cb0b121de406f96db003600ac215802904b6009c0a080e308de01d4038891111c238147208e3f1c8a390c70a800f1c9211fc0604273829e01cc037801b005209cc1c782571999098e039806f04c6136c671828519c9136e14382911c9509ce03a806f0056009c00d802904ae09cc09f92c708b215bc488966911c25c2c647926e84e701940398071004e006c10f88f5028a246435986ad0ebe0e141e988a0829f053c26d827300e601bc014801b04ae0384068833911a5136e03280df004e136a139c14f00ca09cc039807100de227445386ff0d661ab41c283d311a523160bc817318dd229e032814f114e0afc9bd48a7913a01cc03788d2913b006c01492cf299d1d7e03980710d661ab41c044dbadb65782139c06500e601c4139814f829e23a2139c3b906f5098e039806f1c6e33841458e3a830f392c67282871c75053eb4b807300e201bc44e85690ade21dc0c3814f04c625d20a7c56f0ad21514039807100de2f740a7826382a6098c75a4187804e006c2e7814519d5053e428875f10961f842dc807500e2255c46388a7029e136c766835904e5053e0a78ed503aa061a453c06500e201bc09981352962087c45344db8b720194038806f004e006c26d8e6b11fe1b9a139c065118a09cc1eb8fb8918f01d4039807100de3ad47c98d2f1f36053c0ba84db895e136a44ec93d118e18f444e493d913e231e032801b00e201bc2bf8027118e0c8248cc06501a2006cab894fb24de02ea47fc21f0281231e10f813e917b152c84148a180de01d422c92c70056006caaf934f2e152226335959490132f3c72e45a799ee0a1467a4523850e3aca032c06500de01d41c9852308b913ce251843289b742cc2d38809226a497421984db09e5221605d81c29103054c751486d8cb627a228ad4e907a10c4605f919280cb019443b420983aa083a032c209004e006c03284eb028a2214493807100de006c01384eb028a15fc2b4851511d223fc81483490622241228ac07100de006c01384eb028a15fc2b4854500ea2f7442587e111fe420c200845880cb0824493807100de23e403283210aca15bc0fe406581c2037c068807300e208ac2b7886d06a60f1c03285151da5019607080df10da0d4c1e3806500e201bc46383b102fa3b22436c8e901be0344111807100de08ac2b7857f035e0664039837b1232596c1d6935b2bf2587420e886d0aa225a44b5486d80ea01c47f38ed31e26343c28b872290cf01d4039807112324cfa411c4ff178109ce03a807300e209ca291c56d0aea07f2139d6ad1dad082637b8ee303f90196104806501c20344039806f117a0cf438f42098a4625244118209003600a412e964f1c4a57cc49e8273127d208e032807300de333445e45238c0a208c10442678b0a174a104c94f00ca1bdc29186f0829b1524841406580ca05346bf8267127d053697d81fc80cb05340328209072513de1488d3684131a1c07180e100ea01cc338857512921a0c33390130c163eb20a6c0650a8a082449f814d1141082603a807125be08242b5894e841353643188948829b05342c49328829b143407180df0b6d01960328d850725019648580650b322502032c94b029a253c48586cb1afe24fc96385450dd6214440a884b0fc2159449e88812212219c07180df00ca1c8c61c967d21120bb4a7581d30412) (ReplayFast.packedGroup 6 0x8b49bd93f307720d24af081eb070a1b945134c4398de53fc04f822d18de53fc61dcc2716192ba634a86fd0ad2174c77e85a91bb9289e5138bad18fe28e2513cadd18fe256e4ad8ae8937326e431a8a26984f18b460fc63b15352b7656e863518852f9e61d8c4a95bf1594221880294731ba43168ade92b718d462c47598e1e18d43168cc51371186e012828712b603aa116c22d18de1e1451c8349077257849bd908b2e421d64501825f0c351d662c18758947331bc116878514712cae06980d70b6528e61a483b9013e186a508d08b26f5246606996848eb30d241dc861babc24decaf687588c2315642a68a110c7626ca1bac6e306fa0dfc13c816128a50dc683f8355813e409a116c37506aa19843638025045a0eb4308861b04ee0dc4a8182631232193a30dc611004a31bc1ba86e90c360d5433b8679045a0eb433083932ad654d435d81f1250e05ac08f891908ba14140858a388c2331bc37183750dd2186c1aa83931b5218441a497188efb107c3be845e86ab31bc1aa80e901ae3cea1aac6e918de0dd430d822d1b0e0f14637869b004a0d52116c3750dc61ba4637861b072608b24c6c6c704c6241248fc41f08be014c285477d80a6141a30dc025088e137c2b28393184e57540b3877d0cee19e407596eb021223d430d477d89be1594aea8447184e1df46d5491d8262116230ad34910bd184e8aa957a89cb1f84b3843558e1236f498b42e385c60ddc31d8355183d0dde564854d15990b8eac885490aa60b8a1bacc6f17ce0ddc27286e9004a263430982fb0aee18541ba83631da616d406981e903de3c4c04781171fe6200c1b18f3501fe0dc47ed83751da607741a984411b52222c7fd84a705da447c190817300a639a230ac4e50dd2184c1bb826d0dc63752309c98d06ee164c22386130d7e0dd44c58c270cc22472309c447131a0ddc27286e318de184c30f86150dc61ba41c9952506fd185613c802502ce14b429280eb123e042cb75461386ee263463786130a8a18542c986e30dd20e4cb51837e931b0ddc27286e9131a09b42da81f31655263637186e9088e55ac4c6890d0c2b111c01281650a4a193c49346138c2a184c22e864f20f21a6a1bbc4e50dd20ddc2bb839305f636e64498ff887870f0c1e280ea97cf03a406b86771e752c8e5f596fb17cd0dde1bb8c6e923f540c260c6f90d390dde22383770cee13021bbc91f0a8a0d2422386e90726377c1bb8661055a0d24371933d0a3e540c37c869d00963bba1bbc4470dc60094ac986bb1b722c8c1bb869b0e123bba6efc6e907261b8c311837d0cc20ab248fc349088e0094aea853b123e1ac46c882770c9e0c92351c441255a04ac43544e598de139435186611bbe36a46f08593123a139422e864f0c8a412a6cacd95100537b648c85d89bc331bc01286a30cee19e44968ddf0c2609dc37483930cc213943718349045a37841e286fd0df603ac34e86c10662409cb224de1875a24642e94ddf86921ba41c98c6f0d4619e433b866109ca1b8c012837d07024a1c32283ad1b2a24662a28b1e8d4731bc34a86fd14da195c34d91030d4609e4a7e85d709ca246269cca8d0c762d6a48cd3b7118f440c2db46a398de1a5432b86e907261a6c9db8a6d09ca1b8c0128dc30c4209841c08a3700f24f14943810728124c5a272c025088e15a422e8455118e193c5b88e2723f200dc69c84e50d460dd448c4ddd804a03ac8e1869a9bb33b440bc8d529bab0e4c1bf81f30b6d08b61a4822c98930b4462482d29b7f012c8814dbd878a1c2404f4db98d7618542a14d978a520e0230dc4df0c360e4c6cb461b8c36309c0b3914e9b2f54946cb4daf82ca04fa3bec2770efa137c0128165007258e46cd4dab8c46370ca8a4d9ba82614126cbc6e306fa0dec299898c9b2b54746c9ca390ba52dc601286552b6223045b84d918d7614bcab54509927e14226c4c5490aae274a26dc58909b6176a6c3d30f240223d26c2c677088a188a0fdc9df0aa21b8c1a481fb1739360625f82f501d5288e6c08c3f0aa2288a6c0c5590a9a284a6bfc13b127d352e0b286a29a131044a0e4a058aa215245024b1196220e1251bc6e305e60bd451b422d845a0e7a675c349073e4f141c24ce584ee55aa66bc59f281e1f848bf4c63823e318a66ac11f0701334637186212ad611143404ccb99964bfa63fc59f0a9a30e2637c6e926e530de5f983a914f93036272891897cb0eec4704bcf8ac636025cdc0b50b1e071a1afc15306bd2b86641809e92eb137c48c496d83ca05ba4b5c0d701ce088a434c86912d63c6c0be8e9492d721a468449699e7a58347a4495992b225a423d84791bbd25a67ef847f1bc100a60148cd708f211fc66a49599bc63fb423e8fe092af07c42a1494f820e0cf24a5c23f2b6525269e2967a928f4aecb3d40bd820e02f24a0c09f262d006e00d8ee0924b006c49246a380361a8a0adc01b02b50c9600d8324927f006c5cd493d8036362249dc01b18fd24d600d8d869183006c4604931803625b2386c01b0e1924b600d945e924f006ca1f49198036510a488c01b2135242e00d91a28483006c12049058036424a47fc01b262923e600d95c691e7006c57048e980364b52470c01b2d79231e00d89589163006cb1348a78036581a450c01b2969227e00d90f0913b006c9c043bb80360eea447c01b17c9))) (q (ReplayFast.packedGroup 6 0x2844b9042778bca1b8c3628025088e0c9413b94948d4708b4b7285e52e22013c36280250f02104c482888b060221dc097964486fb4b9437e96e50bb61a8c2eb43018dc609dc0388cd106020df2609c3b90725304632d8934980f1bf42fd4a1381ca034c19c415b809e056c500d69306e126ce1bd86e5278a0e7a4c6c44b10051426613827c86e32a7c3188a9a82b7013c11686e30bca056c20e85ff123a08b4027815b0bca10742ff886b0dc61b1422c844508820dc43108a850d7e0d342844371845a056c20e8459088217942ff96490cb61b8c01282772116263400f85090d7e36b41b84261942618f44d9415b809e08b4500842102b6412c227826082b708b4362804f0bca21ac0128a010842104c44586e90aee1174222815b0dc61884542c6e32bea5bc4015972082b708b43628a01084200942f28413009e21ac4cf86e90aee241422e86e304ee00e40ad89c502563254af08392933f304c31e8377933e0dda500c22d009e21ac2f286e30dd217fc2bb845f123b01548258131257e1882435c5e50dc60094223949504ee21ac43b8a012b6921ae48e85fe8d47113450045098d8a00942fd86fd0a1109e613c86808c3717943718a7300e212f4a4a4261a57e546a027c261045a194c0278025127a007c34e83310dd21e141c98695006a1a8c30d83bf0a8a45e469195490cc22c7c1d6912f06f51a8e116865304c21a7402783310f0a009449e86950cc224c437494470dc65b842788c6115c60f041c98375075a09040fa8dec8c37194c2b484e702ca2db42d49186878315a4b75404f845a194c130869522f21a740128931009e0cd4854947b0ca6511c37196e10842104c976825714e652549c98447089a21ac2ed404f809e08b43299179260e4dea027c22d04c2194c02785fd18221ad43c5404f9a3a194c34a869d004a24c436286e32dc213c430d83c1009e5254b9084470d461bfa53ec121073d27c6362926e8e1f1594621853c887b0aa4177957e86db4f146314261845a194c362802504c20db421e841d2d0e105c35d86b51afe5bda28fc19512790efe62c880286db0db4374822d0ca6180c20e83bf14fa16b428f83930aee36e228fc6530c06107468e8577230e1a54214c4bd10050efe60886531a5630f2130c36d045a194c374843d083a5a1c20b96df0d761ad42f4851f0852141c2a28cc5077e0e4c13083ad214a2c7a1dfc43d045a1074b4386bb0ca61ba41b684172dbe1ad428f84290a0e34d42a28d1d077e312c827930d25da05ac07391868a3f009449886c5180e27c221ec36d0dd208b4329870f01ae355428f8577100610f462c451f804a24c432986e50a3e0e4c5428165127a4edc34e451f81ae110c40186e50f0a4bb486d8c070a3e31fa6aac0d7045a194c374860318221084209904b1a5615dc62c845c9a57039c06b8025088609ccada4cc584fa311cb264c7f8d8a009411f8d2b18cb21dc22c4c118ca6009430194ed10ed1c3e116836d1879154e38786350aa630442ac89b08aa7154c9fa4c07804a24c43298c07150a0f4c9a74c3d8ca6461a53ecc3d14fa15346084c3d8aa6152461e863515b5310e0fa9492984f0bc41684c21a2d2420c5c34c11984218d45664a7d982218d456443bf8f0a347401289310ca61b142fd96df0d761ad42f48bf518ca309c1df92870d2a12f422c436d845a194ca2386e32dc231842f2964f004a24c436286e9188631fc1c9939314fa332c2bb82fb06da27140958c958b5a15fc6624c7f8ca6511c21084f12dc2347430d83c1042a4c3463f4c43845a194ca2386e32dc23184b27802512621ba40a18c950726089c53e857705f6310c2d68cc597ae3fe264ac22d0f0a194ca2384212dc231fe8be937a98c3113c098949498b34a4434a4c55934a08041038a208853047c09f805f0851303e7de828d1f31301e0128c071ca2018c4458c0f0709301e32986bd180d312e1d683d31bfa2c7a5fac6bd17e910a601286030bfa10a447f4be18d7a2f82621cd551cd205fc79a4c2786fa09f419583dc981f194c5398c4729fe095a603c5e9070a311c9f7869697eb1ad45424bf3844e050c7348f35121218d447b4be19cfa17f2542c381150a0dfa59bc2f12dc52a1653992f68453035c073822894fb179437186c5004a4e4c604836d1b222432502cc39074e446ca3149ed97e627b45f08bf50aa235da461ca051186303a53bcc0718c12446208888e845b309c5428635045a31bc53b8911144e0ea453e83a715ca53ec59b4a85845a24446138a2718de29dc62a8ae529f60e9c5424c27845a309a572ca6d0982012c9dd4ae3804a312a53bc22d1876244457289b912b6289c53b820b10a220549a58c43045a2b944ad8c3b13722444513820b14ee214440a934b15c52b961168c3b122218b431d8bad13762ae41058a7710a220549a58ae498ab32545134c4b8cae1c2434e4c438c6a315261dcc3b0c5a18ec5d68559137530ee4dc855912b52ba6574895b0b3e2b72574cbad0b3e28e2513cbf30c6a2ada488c3b92bc24dec1168c6f004a289c5748c3b0b06064c10f84bf122130ee1168c6f0f0a30ea574c78527e655a434a869b0dfa0cac19982a915d2008401b93c520960dec1ec88f50bae10ac9458458944f31bc3c2809f1896310caf0822d0cc2316425f84bd144e56d40cb4c59a3de4dea625cc430cc2) (q (ReplayFast.packedGroup 6 0xab60fd8025055a24f427896e1053e189a156c22903f6009417486770cf2189c19882ad0a8a136c171430180be070a156c1fb0f0a1ba411486570c4e012c235802b05d219dc012870904b611c40c9866107161a1c1568199055600ac3748025073e0e8467f82bd0882221c01d85771fde3fcc24d8de485d350940fd429f86a226e212dc44704b508c601586cb0dd6212481588bc845307ec11480d301ae2b8a114c02b068a03a40fd822901ce1e141e3823112ba106c60a86bd073a1e1414f82c12b3e125a118c1fb0f0a08c457286cb045249bc31b423180560d1407380e903f61e141e38677088a36144c596a5073908a6015834501ce07ec32b80250aae08a42a285530d2a09cc25e8d94845307ec0128613127a007c05c802b068a03a42ab828101ce195c3c283c7093e1a1c374838b045216e434a82730cc212f425c82e90ad2412c0b784590802570c374802b0716174418090bf1cde08c442589e30fc23082174cde51fe63f9c7f78f991ff23f6c04680f508f601b4174871884531ba401581fb068a1e141c58627004a184c49e801f017200d4aa480e90aae0a0407383c704522fcc825857708861164200904b0dd200ac1c5802512be44bc14f8231199a26dc4d889ad2a9e26d2313c74503f5184e01581fb0cae0d142ab80e70f0a009431385450eb21a5413984bd0bb2117422a9059080214ec30985508c4f07ec1a2802b0aae1e1451381fb0cae1a543308e6f1421155e07486570cee361434d827b198e09d2180c14300561ba41c88301151a08c431a92bb15e229721a2c1fb0cae00941a2893d06a21d148c389b92dc10d1631381fb0cae1ba44ba86950cc227941a288c30c760ea44cc85571465279658f8d39076228424dcc70905762ad24bac78503f524b60fd8657230d189e0fd865700560094313893d003e461caa4876b040a5a948ae936e8c4f07ec32b91870056111c313825b84b6197e3598cfe84b71b84a138ab5054a096c2a181f125760e7a31bca2700561d643758849205618dc31a862d15062ab231bcc1f186d189e32b80250e1203ac33c95930c4617b4b528c488aa328e456e438d8a7a11342a1421d8c4e1664adb41fb843a1b140fd86532c5908760fd86370b1a087401586e9004a25d432f930f0ade23d448f8efd04be164c1c68a05125a4aec0d79403282e2be490090d701d212fc22e83c70d3651bc2a88fd7137227b453b83b11fa926e631693908aa300ac4f28551137128164ba8637261e08740fd856f04be164c502801916b526e65e2862d178518de0fd821d150a289c31b8ab91372155c5924a8583f625d4015858304be164c2a286e9071e5a8c9924975813e07ee10e81fb12ea00ac9a786530d2a461c25e84bf0cc21b14374838f277636542a286ff0ba22a1255cc62d0c762b444ddc5571375289e513862d0c762ae2541d60112b719ac13541fb83f618d446341fb843a07ea463ca2f07562a02158cbad12b508760158a830562231c2c68ad5261e15bc47a8efd043a15bc40184450b6d24b67da86bf1a12221a463c58d07771b84223856509be2dcc31442b195062b542c4966915062b542c483bb0a8a176c12f821d0a8a1ba4401844705620e9c1a243bb95062b5401586e9071e096446383bb0c6f0064ac243bb804a44ec1dd84451b0a4574a3780210c6d231e0158a830dd20e3c01286552ad22dc4aaf91790cee15a449688c707774c9419983ba8c6f18dc22c4ad5813e2a0a542c2ad07bd26be370844725be1892171c545135e0b8a541c9752c9e57ccb7084010842095c11c876b15062c148aa8b0695070eac5249155148d1dae370876a92eb25d465a8b0c942300ac4e2ca8b0c762d1a4d7c447100525d658683ab2b79259e32e92a692bf195c47082d306520f1a48ec6c712e922f658f896716460ec46188bd290d7050c007485b96260eac52a46a387560ea4541461b843e027a2acc11f27351426090940888b7041c3e1437fa7e614221bec9c502810dc602d805f03950c064d7863513dd09de47b863518a908b6517863d14a907ee58783ab013e29420adc95f18461564504402b845a056c0158585163610742b7845f22c6176a027d169136a22f456c402b809e00acb49802b0c7a013c11682770cb62e0c589886b1b121b2c5c886eb10920e9c5b0937b211607ea13bc04f005608b42f2863d0bf610045c1886b04c345545c8402b809e00ac1b8407195a218c456a402b82b608b401580710bf2013c37185e5123a116c32d92ed21b60d242749392825f04bc5648551136104be2a4855704c101c6015822d288e018c36280250826222c2f2804f0dd209dc1c98071126a241409795e080e3511c03185e50dc61b1412b8a7300e2186ca4a8447150909de012822d288e104c015806311161b8c63085e5009e1b14180887706fa15144828277138a04ac2bf89b10a9209821bec6e3005608b4a238063004a013c180887718c208b4a23837d004a104c44584010bca1b8c0ad804f0d8a241413b89c502564acc2bf845d136226d4130842d0d96168c851437d845a104c2008025111608b42f286e3009e1b144828277138a04ac1bf94b1075a26c44da826122d2168c42d87de86030094a23841300c6222c2f28300805708b42f286e302b6013c36286e9004a5b94b8886a307261e04209888b04ee0df41ea82190056) (ReplayFast.packedGroup 6 0x2982271c65509c5271607282a9156926ee95d8fb5136f07c41cf49b5a84e294c7da482b8cc220aa4d8c39d156a0f1a014c8ad005205d40ab4207840e26a24d6c1e72cc9268e074960e933f51f4969499d81aa035c3414999ae860b42100c20304022fc24cac62b145516de2db85d8840f289410389f2932731544f7498996720eac53f465f8cbe18624abc6b90d7e07d44ab497588da1152389cd791455197e32f821d0c5630c232fc21d0c562f9a1c0c52f07010d667688fd906b23e5a159c2b30e251126224865e92bf526c6068038915b22b45318e6c926b33841428ce2925b0bf4b7149239dea05d4742491f852e0a3c7e8915d1f55245660085a3180523ce179833891c33e640be8eb4918749fc80080ef1bc5181e30386090c163faa303cf930c0e3e7245ec32b07a60aa41ce489fa2ba4e8c1f044f789ee532c692828b1ed113de7c584f71eb922167c18fd1052235b2404c88505162022442ce4f02ea3ada42dc0f12209214e7ab8dc505663e12428c0d501ca0892425c2bb2dd1212611280e5067120d62bc8b80905b00fc01e800e8c8f34fc6b786471acd1f9e07b82128c33596430c47e5958e118c5734619987e168c30c47cf9fd6182c7ce47ada5ee0e023bec5850a164d6c9878b271dfa435a0afc4a502bd1db604c809505a91d6607d91928e8b0d3c15283a3156a1fc2390d6af16751c6610086368e2f0ea451746eb9196227413246cf951a093c58046cd82da4e2ca5393968d9724542e546a382de4e2ca5c96888ca305bc9c594b901a60794442463794be082c53c427784ee5854ac08bea8c630bc451b41fd8b1e07f2313c1011eed184e0778b5e882f03fc20b437781fe0dda308c0f713cd0cee179833a862f035c18b4557811e1db227ec1bd09fa050a2a9c399212915462508c7c80d701ac38b454d80ce4e7a0afc0fb02bd15261708e1c89c7162cba244db85e2348a24dc47b1245121607e950680fb075403e40c583b60312212c1052e19105e251925e86ef0754b824345ad1a44ba18bc0dd11e50beeb4688e084ef296c4d1820b14e909861308a43139a080c5ac4261875255d452641fb87e20696030842a829b1b8422384df0aca20ca03dc5450bb60bea038c4470dc2137c5b99336809f01ec500834504ee196caa4807100f600ac01286e90bca20b40fd944725ca24d40a684010842104c0d2899f032a0d44450951721c20e3c2bb8c0f009e2a9c1308bdc84ef01c41a2807b00561ba40a68a01013e069620b838f062d013e02787e710a20692130c84b10921f843f5804f13622b34565930b159108c68f6973c80e30d1403d802b046209dc32d8a011326511c0fd840100e209845c1407180561b2c1a2863d00e21bac42588490fc21fac0278aa713622b242128aca84ef01ecb3c863d2d3d08c6015834500f6121432d8a01105a07eca238377170608c451184010e4209da1bbc34500561ba41c884850c7a2a5c102882d03f60ddc2bb8a8f098e3fca242c07b013e20d431e86a3145a0e9c5184441933a386a20bc56f04bd103eb218650877742cc9a5921128010cfe95d83a0825f1dacb76869e80e318f4318807b025e0cfc4dd807086e326549818988867f15a434f8447257e200a18bc589040a087c89d831725ca1e049bf92c9038e04840a2431798a60dc4158c2c7067d0a7e0b694b909c6547a116c56518f10696a598bdd1551053603d8a0104d60a7c03d802b0dd24dcc10285e5045a0c5c1d582b10c7a2a445478a8103f6196c54994470a9210040a68a950fca118c3e795b9034a121218bc6c50ade161458d8317123e5b32158c07b0056216c0fd865b07750a7e03d8a0100f61ba4207829f0c7a28bc1a2826b053e18f401583ab152e2a3c54084c703f60ac4549440f840a4dca14fc07b053e103c42d882d1401103e03d8b83053e00ac42d8a010cb6511c0fd840104c10eee03d8b9117062804af59154868b01ec63742e984061722158c6652ce90a7e03d937084ef1c6c27742318d9a1b3c5e342298b0a0eea0fdc4472a921794b77876a80f708a413b823103f659ac3c28a270b1a1b1c32b802b004a11ac03d85652ce618a448f8411113e221c1528ab5074605744af4277805607ec3c282290cae009413b893d082e096c34e832922be0aec00f829f01ce257a13bc23103f61e1451386e900560e2c1148657254a01ec2b28a271876089c13b8f3480f70ac42a88ae90a9a326c1e5807a855b159499b425b883a5b7a118c22903f6195c11886c708d62b82118c22903f6195cb24802b004a189c11890df1b0a26e435f834f1b860974156877c846307ec313833104521b1c32b802505d257ec11880b905aa0a94131904b055a117c22e8411110e4ab2118c02b03f6189c01282e90cee1c2412d82290cae198495287852c92007c20f816d055a117c02982270dd200ac1c5834511ee18ec11886111976287a1a2c5ad1e6e3a647148f3502ee2f5a156c02b03f6189c01286770e12096c11486570cc24a942a28893187108a6156822903f6232c207826505c7417c6d342ad845207ec01580250f0a0ab449e9549003e00d41a280e901ce0f1c45042ad855a1ba401581fb0f0a0e2c1148657144e189c181804b06520d1407383c70d9611ac015875905621bac42987ad05c60ec44e242e385c63f621a2c2ad12590b8e1e885bf0e45)))) (q (q (ReplayFast.packedGroup 6 0x23244b281810e0658a421f85370a5e393411f8a752d4131a662f8e4c98c711b47ca4c61834e441cb1e4c5f833206743f8c7f11e113176644949105560abc7ab8c59a6123e1262ac0651d69314e575817f0a4a15647264c4b814e0abc1cc8f84989301947264c438a4a3ad2620d4db1c9930fe7908d2f15d605fc87f8e4c98771f4c3b780f90b82084c18c9562934f1b0c62d49938e1a099231bc637134d1c6638c89928707222c1c14b0d85460b4a57ac203181d2b162a78b0c8aff013c6be44299f4e3f341458d68850b0a1427b42678ba61bf434e8ac50ba656c41338589187610a422a846d0afe050c02783032a3a0cbc22f80772586412c01080232c8e215c6be8393115a39647308af51c992b162e985d9085215fc37e869d05ea117ca8e833504322b14825457f897a1152214c57f01ae10a22bfc5d30dfa1a742e985d90b12099c0a18c3b009e0bd4a8e880307da113c42b8d7d0afe0094075457f843207941c9857f1c7a339c14a89be98771764b938d932a3a30ec03191e908ba0fb417a84bd124a01e443e4c3b9b2647a422f4c398b3e46e46b94c3787d211f443793c3014930c62b585751386566a613c54b0a8e275a4e6cb5d13b6082c5d14937926e2732611c0212da9308604892728cdb19b42344c1f8d12133258ac773224a2a745c74af3897e175a4d9caf31541120e1dc83491366120a579caf316291126018844912bd303e2aa8b1a981b511c605c44d19f5300e7be8d271efe31a47b54bf784aa094c01c4bf587121b7c1c9482d905a464a541c6b50d7a2a0cadd4bf380da024c25487be97df047c1f8893e95eb0a242f98af52df22b1a5f6c289144d2a9e0e581c70242599a367c6cf16b52696595853a8e332694553820317d918de31b82030e322fba5f8c52902d92fae0278c0a8bd7316422c45198ad231b2217c4d70da2167c2a38d730c2a225442f886110ca1f843f7881526ce14642e2804d109e10bc2f547a38a8e167c26b87a2975b1b145d64be793e62084a844be588fe410c2434bdd828638a24f9c4a108f244c2257c7530f76145c2578ccf29c520f6917883c8a4705b40b7801f01a6412a108cfd104223b1c2878ebe850b148c5ee8be5050a27cc2898cf697cb34842898cf497bb3d64148828b1d4d2f66a3e899d2b3a1a0a24cc183093205f47034bc781ca2f1a5e9d36d190e2f4c620818119e52f4e6438cdd19bd2b367c18fd1050a3eaa558c54b0a9e2b32291cab10a263aa42918cf8978f034c19e4bc39786350c14a8f64978b395c69f81751d752f0e14982971a3d2c7607491bc9607036c06793d916060cf20e4c1cb163a072256dcbd501ca2f0a404c8a9101205dc0c18cf9051a33da404c8091a6e0a346a44aab9556054c56d4bc3821a0cf2283d5430a0d27164e281972c892eb632c9034956327cc7b34aa39546054c5584b739c5e344c0ba8ea08de71b7c3794b7180ce01b46a84b5f8e8204fc4458cd495db0d3484e46b78d6e2bb23a1c4bf0e852ce67c984af1f352cce39e8667121129ae1528a6a92771084209893b10ed2c9e2e582d6864b222c1924b258d8a1aec2f38a74964700ac6054a758dca222c53a803892770594582893b04f9098e35d958f04c52c7e2cc90b721652c6e58d934a963b078c5ea4b1ba16a42ca582c6e516092b761a68adc962717ec2fe806306492b8e3718ae2961b4f9c8b547a789b21e9a465c8cb04ca1004230935494a74d9c85a8a5296170c641878b12926f003c49b82b71ca52706b1789c0960b0d34af74b01a8ce11ca57cc56511d22bc609e841f2ded23b647696b895db1aec35f8cca8c2b18546b94ae9a916140a4ccd3eb13312b966648f8095c7586c08f92fe95bf40141354add89ce362a56cc2a52d952b5607280e70d09120e1dc8482922302646c648e9922223a2569d0d11b4a0c6a059c58f0166566224ed377016a163c0e381210cba2f0424e4ad1806e569a1e7c58708324c3c2b7941d079e176c8e08b31092d1df62b7877c9587168c5614ac9960e0eac5244ac5803a03aa535c5ed14d52af65ec86ee9573153c66b4375869a0dd2387c4df0e1d2ab606b8ade81a301640684aa981fe46b22a8c3e90aa129f61a88a7c954f0f2462a407985e601e2542c6d3197d1c560cc871483db5cb40f64a83966e0e1253fc01f032d28ae95083b914564dea53dd4270b6929e61c783e2919b23342194a7785020bf41ee4a7582ca2cca21dc0f50875158e2c285d70bb6158c3224a6b869631ea533cbf50bf9299657684c71589103e231818b081d298e32d92e4933727041d5899a949b29341d58b0a886f03d421b4a618dc223e252fc8250e121a6a52ec2a717c9296e9e383d30739294e2a7965688eb11d47fe4245848a23fc06d827c9477458c22e4a39805e00c42f74a37a20247a41694a3391ae176a518c057209a176a50eca1d08c627fa516d0272bda14f2515c2bf22a1289e51d8ac701422a224f9cf591a620a146a2447588ea2fdc23a89f2944708fc955483d907a5b62508d6a51d6d281662e863318bd0ac6a9f83e080b7016c1584a0195922b4c55e8af7159527ce1898b1c93db27b453284dd14cd27bea53816f03ca4c324f6c4d909ae29aa4f3ca89075628ea4f2c85107c1270e4e18ce893c7527c67645f5880a17d24e6c9371c71080610089cd041629ea4e6c9f30402) (q (ReplayFast.packedGroup 6 0x39340cc950e83573e5c07682a11f2609b46e281ab021604247c38f210a4e3e4423f80490d1e2b3c3ea87330a6d149e22981ab84da37147cb82a11f26128c00880d701aa033c69781ab1e421de47c385950a4d2a1e06780d701aa1de47c38f9701da20fc1898acf0fae44d4969886f8a1a3582405cf871eae210c8b794908b2b11dc008826d1b8a3e5c1bcc47b1f2a11fca978f90835737146978f97094603b40fc83790c86119c3eb81ab1f22165426586f588ee11ec336d52f1f2914de07680d329b631a405241ab83564a12136c0110206041c0828d2f1f0e119c6b18f9700220a847c981031a5e04147908643020e3e1c25180ed01ae1cb439787990fba14dc26885b90e3e41bc1368f8e8c87143429286111d6914de0838f870d1e3e5a233cf2118a634ba150c0111f2e11342908f9108ce371408181071a5e1c7c7c392cd0d1e1cb4150880b1f2a5944302804f0c85119e06b8011089a3e442908f9701da11fc2338f87021a042c69785370ce63e7433696511f2a463c70b4673894e307a336cf911f2e11fc00880ed19664ab48e08f950942132c2cac5b9123114de79087d70faa1ca43998a871881119e008809d01ae148418184512e7500467cb80d701a603547cd84a5002216fc79081090b9604346978dc51f0e119c293cf9701da2d2c34793aa88cf00441828f9301a6035406b8f971f3616fc79085cb1b8a16ec7cc847f089a3e42182c0d301aa035c7cb8f9b0b7e3c842e58dc5060a3e5429b80d301aa035c7cb85bf1e42172c6e2810d1f0e223406980d501ae3e5c2df8f210b9637140848d2f021a3e1c41f8735087f1ca45a543059f2e16fc790810d1f0e034c06a80d70b9637140848d2f094a0fac23d830514e21cd439891350f5e258c2ca8466860b035444640119f2e3e6c252843f1f2600446e285271e4204240868d2f1f0e00f40578f9508f61bd421d830528fd02be0848d2f007a04347c380af1f2e1294076866d099651fc3ea8bc90e6620fc15582af18b119b67cb80d70a6f11dc23f94771f21149e046806d1f2e129407681d50a4e2aa43df83791a5e042c3478f868a4f02bc7cb84a50cda34bc0858f8705be0b6c7c78f850a6e1f543e487330a4e3e541f5847b10de31b2293cf9701da035429394911eae4c1c155839918de02a2293c47708fe149a336c0af1f2e129407683790fae132c23b847b08fe3e54293cdb31f210de601e807703f23e5c06991350e52356c5ef8aeb02fe3e64726811f00ca14346b081f790463e42057c06d1f2e12940768f9d015e3e1c086810b1e4234bc1bc8f9507d611ec26581f70fae1f5429387c90cd90de67ce80af1f0e042c697810d1e4201b47cb837917ca449c3eb86730a4d2f960578f87021a3c840858d2f1f2e129407680d70cd22f947c885270fae2616265862788ee51da293c0d3226a1ca425885271ab6143475a817f18910de67908f9d011a3e5c3448aa8815f02340368f97094a03b406b80d319660c0c170868d0c4e2aa43eb87d50fa63c8439487330f8e090c76581091086077c7c78f091a5e1bd475a803d1f2a049c625847708fe05a47c88379262608fc4854011887e3e4c0368f9b1f2e041c0828f871e4200447ca8093015e3e74170868d155102be7cd8f950126041479081071f0e01b47cb80af1f0a0b6c3478aa8815f3e5408381031a5e3e5c06a80af10860b0498348439a5e2f249b08f56815f3e5c25280ed01ae0354392872f0f761f748db84d10c0a1a1c33f4011820e3e1c7cb84a501da0044392872f0f761f7405784cb0c4e0f9423b836f9df63e72008c1071f0e3e5c252801124c902be7cb81071f0e189c7ce84a501da134434381031a5e210c302899c8023041479081031a5e01b47cb84a501da1f5c3e99135015e01f44b28ecb00222bac78484330a1a4f12057c1071f0e040c6978f9701ae0b847ce80af08de0f944218605104902be0838f8705b63e141708f9d020634bc7cb80af09164c247c88bc906dd10fe7cd843f130a41cc7ca4c6f833a3c22543cf21007a01dc0698c6f1ab526167cb84a501a626143eb87d50e521f243998a871f0e041c086810b1b8a3c84697847b29b600f46ad8e4d18df2f7c5758f990a520192543cf9705be0b6c7c78f85150e37146378f91169631e62278d2e98df54242bc8c6d87323c225a5c2971a752a1e7c28f97020634bc5a58f57058241f24c2cf9701da132c23d8dc5020e49947c3443f9f2e3e6c252843f1b8a040c08381051f0e14dc69780671e423e5c25280ed0fa62594765818515d63c24a3a8f9892cb019c3eb87d30e5201f400191928a6f49947cb443f9f2e3e6c25280ed011a10fc75a806903be14da464c44d1f3110fe7cb8f9b094a03b406b80d5019e10fc7908109150e34bc7c3803d1192538404048c99a5e0a5c7c3480d8306393237acd2f007a019c7c3808d1f2e1294076847b0876132c15787d31f0a3b2c1218f0907323e3a21fc08d1f2e3e6c25280d503f210fc286880d00fa019c0008d2f02163e1c37a8f950876223615582b7055e3d5c9838f848deb019c697965108a2176429186f500562612406cf9701da1c943e984cb08fe3e442268f99089e34bc01e880c887f3e6c0ea808d1f2e1294076843f0a6f1f1c3e984cb0a5f11dc23d8c62887f07e40678cb300ce34bc0858451089e021c7cc85d9111a) (ReplayFast.packedGroup 6 0x19c0838f8700063e6c0428f2103aa3e5c2df84a500221af435c86bf01da32ccb9f83951e123e3c04783cd2d89029e0008dc5020e3e1c0018f9b010a3c847cb85bf094a33f40008dc50246041c7c3810300063e6c0428f2103aa3e5c2df801101da034c1bb820f079a3e3c1b98c3e8003000c7cd80851e423e5c2df84a501da023405384cb0faa1f4c3ec87330eea02bc1bb80a50002011c01e807d1eae34bc8f48f87060e02a2057c0af1c9a021479080d318bd029e7cb847f014e3e42057cf9700063e6c0428f210b7e12940768045034e0a847c880a711be0292053cf9701ae11dc23d94771f2902160018f9b01ae034c06a85cb021a37147c383db1c9a02bc3b380a7010a3c240ed81a1022a0632053c0af0e6a034c06a80d70b9637140848d2f007a3e5c07692b714e2029c7c886271f2902be1ed8e4d01a6035406b85cb1b8a042469780031f36004489a87291ab605d40c18eb51f3204a4aac83970a1a3e4c1828963015d0f6e084810d00063e6c3ed8f0903b61c7c00880d301aa035c2e58dc5011a0424697803d021a3e1c7cb80031f36129446182df05b63e3c1ca8f84872f04a42949558815f02bc7ca42a188fe237c92741239f2e000c7cd81051e4216fc08180ed1d6a2bac4de87730e52048a001c0030c8908362288f92825b11ec1f78f94810b004435e86b90d7e32cc1578396800700447cb850d010a3e4400182a11a5e30a4392872b0f761d4c3ba8d611f2614842998f991d6a134c5c78f8f1e1230ac0ee812d1c9a08343ed8f20841b170410692168543000c0428f910a1a3e5c076810b020604241508f871b8a3c847c9808d08fe14842998f991d6a170403481d118c215247268f9d00a60f6c39a8737224a1fe43ba8b8f0ab626f478484eb033255ba1edc0110d723e5c659924f256e06640ce82ab055e3c242a98f848007000c0848f2105423e4c29085331f3205ec75a42a1810a3e440818dc500923e5c23f850d1ac21ef439982a0800702147c880111f2e34bc1bc8f9309460f6c094852524f63e641b994f71f1e000c6e243db8a1a02147c88f971a5e0de47c98d610f7a1ccc02183e7108a004435c86bf01ae034c06a853f15d6172c6e2847f150d0de6290853311c102162868f97010a032c06484a31f2611342998f991d6a113c69788e100221af435c86bf1f2e03b406b80d301aa033c6598d2f06f23c842e587791b8a3e1c38f803d0d1e3434a508117055e3c241cbd73f1f090de66978f970b82048c392872b0ea61dd44238b8f242e04441068f08824734bc6ad919f1b8a041c38f40858a1a00447cb808506f23e6429085251f263ad409184531a5e01fc83183968247114c0088d2f02ea3934091882286f30214008854507b634bc1bc818511c2060c7908373242639321edc54500221ae435f83db089e14fa1edc0110d721afc1b981290a6620ca1bcc085002234bc1ed83791d690f6e7cb83db1e42170407681d11a0e134e286839700210f6e286801101ae034c06a85cb1b8a356c392875307b63ad41cbcb8f072e3c221edc01106f30dcc094927a810b004406b80d5019e3e3c0018dc5010a3c8408487791f0e0b7c1bc81d903ba3c2475a834925750de6697803d1f0e02340768297200102167c781f9010a34bc085805707b60de42298f9886f30214697810b1f0e0f3416f81d300063714046850d00223e5c06980cf0b820de40c0817b1c9a3ad429990ff1f26222c03683e511990de6046887f10b502160e980031b8a02340088f9701da019c01e826d1f3217040c28bdf0e4a1cac3e3877505ca23641cd8f0880073e5c0768103020e04146978f871e420f340e9826d1f3202140d58003090909b629086431f2506ae2e08185238e2f7a008cf9700220de46e284d31f2216540d58cb3094e128c2508f9d1f263e542958531091651920d5c3791b8a06ac7cc826d1a5e041479081851f2e17040838f870a5a1a3c699452d8b2a14342698f9106f237140828f2104da34bc0088f97019e32cc002803f008239347ab87f11f26184475a85350a5a2fba3f8c5950a1a0de46e281051e42041c1368d2f03563e6400880ed0a663ad438f81d11a1912160c2806703a6121461d45958c8a0042269c1ab04da100422f437984da34bc0d58f9900223e5c06985951f220de4470818329ee39347c9853300c90de61bc80cf01ae004406a84d31e421de47c3826d0fe234ba2cac379019e035c00880d509a63c843bc8f8704da34bc2ca87f1911a322237ac4a11f2916561bc80cf01ae004406a84d31e421de41368d2f03563e647cb80d3196623840c18e4d00ca047c29a852d07e224fc405437980223e5c23b83788a6f32cc37f44d384da34bc01e81ab1f3200447cb8bdf0e4e1ccc2698f910dea14da269c26d1a5e06ac7cc803d17be1c9c3998f9701a611fc92794db18d109b6069810302123714790826d0332069c0ce87f11c9909b60818dc51f2e09b47c8847f03563e640848f210b82042c7c380ed249e1cec3ee868f09a509b61368527889e3e4a136c1031b8a06ac7cc80111f2e09b47c886f51f2e128c0848f21020637140d58f9901a6105c3eb87d5226a1ccca6d8e4d05420024219850d0a263152150c1031b8a042429b8f2084db042479081031b8a3e5c076847f0092105c3eb87d5226a1ed43998979004e236c0528eb509d6))) (q (ReplayFast.packedGroup 6 0x7740a48f9b114e3e743039227226a12c20a4cf9301ea16ec06f8a591f2a11ec95140df8e023e72062c0171f22057c0c68eb51b8a000c79080011966114c69781751c9a018403c814904462f5406f81990b9e3c247cd8117018a3e541f7887c829332cc0018f21002e3e440af818d1d6a114c69781751c9a01e427f806105de4c940a442ef82be000c790818d1d6a32cc00080171f22114c69781751c9a01e47c781dd00d2371407a8225033206bc9be8f09022e0bbc7cd84a522163e1415f809e85df03d40468001089a3e4c251910b1f0a0bbc00d870d1f3a3e541769137276909460018f21196601e41bd418d84a20c140c68d2e860b000c79081e502d6007c091418d860a3e4c0018f2104a253147268dc5278a3c240d0815f03ca05ac0168011008a05bc000802b031a3e5418386070c462ed437b92b511d9063623d849b031a18cc0ec430580063c8412894c51c9a005c7c8844d1f32060c63c425184a2057c0018f2103ca4aec0b48035003e21f40f28169005a0f5c4d1873884a3057c0018f21196601e40128dc5002e3e440af8251060a06647268045160a14340018f2103ca30941a5836107da0e5c1c18f9900ae060c6974361804a00047c98c2d1f2a22744858057199a34bc1b08607060f0bd425c91f6860b000c79081e50002120c1114251802e3e440308b0502be000c7908cb3004a094401b824720e223a45e0425180c201e41c1415f82be06646e28001002e3e4438e8d2f007a3e1c1288f5717921e0c8b7926884a3057c0cc8dc50002005c7c8871d1a5e00f47c380f500c62d2c39387330c26028c7c282ab22f9057e7c3868f02bd091e08f882283ef0aac21d415f8002005c7c8871d1f0e005c7c88dc5011a000c79080011a5e1c7c01e926902be1cbc902844d0fba2ce493285b9044a07340f388c305be3e3a0afcd2f00063c847cc88e108ba060c0af8e4d1f360de4a62415b82b6411438941d981ea3464052418d807a49a4393873301ea0294a3f81990b72089200bcdc500063c846598017031a076403c968c83b3000c79080111a5e019c23f80f5011a32cc03c8f8f03ee0aac95b873b0e661f7489884cd0b721a1c56d81d9239607340f2873f1d6a23841728175057e393427e86fe83b3000c79082ab256e1cc47c780111966085445881d905ca0bb415f8f9d0dfe4df445384b9036639347cd8f9523fa3c220eccf8f01ea02343e381dd03b23ad4784812725760d2461241f780063c8465980791f1e0044697806708fe03d4046800103ee066492787310e761f74266868706720b6417787c703ba076475a8f0926f24aea0fbc0031e4232cc03c8f8f002234bc033847f01ea023400081f70faa1f4c3ee8733249e091c128833905b21f1c12181dd03b23e6c75a892f1e11094600880f5011a32cc1288f9d05da1f1c0ee81d91d6a0b6eaf68f0884a3229c34985d104cd091e0018f21196601e47c78d2f00ce02348e5971d039a07945098f090e8e23840d082ed1c9a3e7427e869283ef44c426685b90d0e21220c6c0171a5e3e1c6e2818d08fe1cd43eb883f2922535415582af1eae31647ce418d9f0e10fc69740179b8a11fc0248123003a007c02a80531eae39342f9818d1f0e1c0ca4882510e6a005c376418d88fe01240018f21002206340fb8f930f6a114420684ed1f3107de23f80f500063c8439a87d7249e132c0cc81a10b7216c4784418d88fe01240018f21085a0f9c3fd840b0c0e1ec445387bb1f36358428b850d02bb556475a4011894e12947ce88a71f35000e00080031a5e004475a817323763932091c001209502be23f87b8802300440018d2f024602bc7cb4123800634bc0008f99030220bc72640af81fe4f1428681eb28ea114c5018f931f223e6c59c8d610b7e44d43eb9265224e132c7c3868908f23e7452c8f948023000c6978001002239340c080af1f31040e00080afa4ee114c7c88f091c9a066c8c28f9b08a23e5c59c80ff0b7e0a84053d1011b8900460018d2f000220ba001c1f900ee05fc0c28aeb1c9a3e6408f84671f36000c008852917e205ac9e28ae301ce3c2491996511f223e542bc8b811f2d0046001807703f22bac05389b7002102a623f8f968023029c03b81f9030a3e64233817f1c9a2bac08f816b002237142b290d280233c2459c8f93033a047c0b5850d0021029e03b81f9030a3e642338b3902fe393457581eb02ba371405381992bd9029e7c993c50a1a047c008c8231f2249743de8733249e3e5a001c3490006371403b81f9030a3e642338f9b03aa05fc7268aeb023e03dc61f9173257652e45f880e51e1214347c98b39033a07dc7848f8f007a02347cd8067000230dc92e8f950f7a44d439987bf01460b7c1558f871b4e0ce2001c6bd0d7201dc0fc81851f32119c7cd81d502fe3934575811f01ee019c6598059000607c40f58f09069252e45f880110aca0df2008cb391f2614340478f8f01ca016404a81990022091c01c83e5086644d43df82df1f0e021615e82a880233e4c7c2910b295a0054a424003869230fa000c0cf01a6004435c80851e4200046e281031a5e029c0cc800302fe30fc726805916bd000e0008dc5020634bc0838f8700063e6c0428f211f2e03b405780a91f0902be03381d50b7e129404882db1ae2380c55487750e52084c18c919e815300046e281031a5e) (q (ReplayFast.packedGroup 6 0x144400181aa867b000c3a98eab0fb63c220d5c0fb094a16ec39287d30fea4674268863d0abd05067cb80751f3216ec2c9834b1f220184013800301fe06ac75a8511141e55bc29d8f09089e05047554309804e000cab78c6f134106ae0ea8f9701fe129403a8f990b760d2c7c88003000220bc69780670612449c265868708ee4bac6e2808d007a356c0d5872507920cf403e430983aa03fc00187d70fb2259439487751ab64674b7987e71b8a0c247ab91411f0d0d2e1a581dd1a5d0d2e03a840100ee117a182c4bb03de16ba123cd2f00060004394837680eb3e5c000807502be091c1b9426d800211dc23f87c31b89091e00182471f2230a439787dd0e561dd439287630ea601dc79080ff004e04cc0008199250a37140da81c11e12023c0e7820f0b7e3e6c13685590aee3ad41828b8f2d920d2c5048e172bd1091e7908361048e3ad21b0c44d1f26114c1b08d2e86ef356c8ce8dc503db1c7c66691fb03d90d86308850d0a2e16b47cd41419a5e000c00090630e56356c8ce8dc50e3e333405b82cb03d901d67cb8027000600041b08f9100c2114c2268d2f1f260ddc902814120923e6c0888eb50a2e01d4a7143779f2e34bc07d8f93000606640dd8dc5007a356c39287270e6602949da84771f2a091c75a84af06eb54bc7cd436186c2458c6974361804e050c001819903760d821b9c02702850d869428dc4869703fc00180011a5e019c0218c2912021c9439583c90eea083c26287c7067b0b64186833d1f0d0c163d29242844b17042dd8f211f36052625d9052818b125c905911c804f02fc01393fb018a089420e8f991f2e000c0a4845d2dd60bbc2368f9508f637143e58f210b82287c510862d1449052601380c502920892177c9f913fe18b44fd42259f323e5c0018f9108be11542368f9508f227dc2e085bb1e423e6c0f484bb0b5e1e44b8740c5a4c202fa013cf9709d6000427f84fb1f2215940628477004e057e8dd8d2e824b18b44ca4027800632cc07d804318521c9c397879f0fba009c204840d1f260f941f48f950136594433985f31f3a3d5c9578617127d031606280030aca274a062c4ff1f223e5c2758003024a3e4c1f3815f03ba34bc02180c51851077600091ba82bf13fc7c8800108fe37143e580590f863c840cc81b51e12057c8258d2e82bf073c07f850d000630a4392872b0ec61dd410785bf1f3615649d68eb4824b15cc27f8f91024a11e463141258006013c4ff40c7985211e41f480c5a9761c9a05fc0030b5a2f5c7cd407997823e42039d1631e41005e0a1813f024a140a001cf97002e000c8808d2e800701cc03c801700063c8400080bf044a17442c38f990f86203205fc079002e000c79081e703ca0bbc75a822702ea0f749548e4c80e701e40398f930946005c0018f21000232cc06285b905de088c0c6815f1a5e02fc0ee800100f2000c79080c505de088c0af80bf018e0f246598017031a0aac37f922f05963e1c5e4919910850bbe00b910100063c840f28eb500f234bc47081751c9a09462b7814282bf03142dc807900e63e4c251801700063c846598219031a34bc07d815f03bb2cc446b95e51c9a11dc00f805d02ea132c7c88eb50fae0f9c0b591350a1a10ca0afccb3002e01e40c68d2f01f60f240398f93094601b491786ff1eae0b14165815e831b4b0c823911c818b005c88080731f26000c790800100f208940f28eb503d23e6c28b81e31e12023c0f38f8f039a41a41138851094601b400b8d2f01f605d472687cb16624aa423b83b71f0e152416f8f9d0f7e1a0c89a95fe80f301cc7c984a300da005c0018f21000206ec0d881bf1c9a3c240628d2f02ea060c75a8f9903ca01e411581dd031a11620eec1db1f3614942d6418d879234bc07d8cb30dfe017400091fb09263d5c9f6937f058a057e7c38bc92d6a3e1203cc01700063c840dd8e4d018a34bc0c18f9901f606c478481bf00e63e4c251806d000232cc2e78f9b0dfe076c03c8f9100ba47ec249937f0176210c7c382c50e52380c7c24079802e000c79081b11e1206ec72680c51a5e060c7cc85cf1f36076c2dc81751d6a079401f8073022a023c7c9815f00f23e542bc8be680f3000c7908017037e32cc37f80c51a5e03ec0dd8e4d03623c2408a819900e63e4c251806d091e554c41e8f851792442c03c8f8e82bf0f9c07d84a301024004a3f854d0e5e0b6423c8d170fba172c7ca84d1097219a47ce40c5a202005a039c0172202005c0018f21196634bc03980c51c9a1f2c598865d02be01648c0415f91c2248406f411785ca582a06fcb3100b206ec3e590eb2415031669780731f2203ec0018f2102ea060c75a8f990a5255649e280351e120314945965125223e6c7ca8f9d0af211e4a8488210ce503160018f211a5e05d475a81e503063e64294816f072e55640158cb30d6e005c04a8001088a0dd495687391f3a1a6c38f868926b22bf2039c01700063c8465980731c9a060c46440739dfe1f2a00bcdc500063c8406281e31e1207a47cd81dd031a3ad400b8f911a5e23840ba8e4d09fe045c0f38f8f02be0364008806901ea32cc06f8143033206f410a910b0d2601cc7c241dd802e3e440a4c0010e3903160c68eb502be005c7c88dc500063c8412880c51f322384697844f02923e3c17983d7078d05267c98513004a004403480f5011a) (ReplayFast.packedGroup 6 0x2dc061849f094e48cc0758f9d0cf2013c17a8f870e3e1a3c57e40c3804a000426892650d123e1c11b8f9c816f3e642dc80051c9a02a47cd85d919e2079475a40a9800a393400181f303d207bc75a8f211e12066c4de40118b723e5c0028e4d00063e4400880a9039a11446978c2901f61cac3ba80b7094a3e6c2e781ef1e423c240cd820e816f000c7cb8d2f18521cbc3ee85b900e602dc7ca40a980223e442dc8f970152173c7cd84a50186114469740c3800630a4039872f1f2a1f7405bc489226102a60088f910b723e5c0028e4d0006000479080ff08a234bc61480730e563e543ba809b096a59440758575015205bc75a81a9137902a6318802b0e3e26fa039cc29235627ca008cf911f32001472684ed000641140278a0a800b001403980f101523e4405b8eb5023e3e5c13680c32a1e34bc0088146818716145e794c50bb502de7cb81dd1a5e02dc0908f0902823e4c0548f91000632cc0618c29094e1c947ce8753255e14345c740b780e6052478480b701a234bc029813e81a33c840548f9101e23e6403980050b72000c021872b0eea23649038dc4816f02a47c880f100e600140008cb302b23e6c0f485cd1f2e09b48b18d2f0022030c6e284a7016e1f0c7ce922f0036329457480d082b3052478480f11f3200142dc800300021444755875d20c61ff4395855b09d6057c03980031ab6051e0a38dc482931f6c0a480f10bb200120a4c0a901e201cc002955526b6050a021c04317bd050600080f1015210b48dd8456815302a407881dd08b902a663c8f9702823714054852f0023000c6ad872f0fba1cac3ba87270e6603bc03980050b72132c25284a709423e6c7ce8f952ab6026c62e8f091f0e23640088f20828301cc0018f97089e34bc07d81410fae1ca4b79919d1eae450438f40a980e600142dc8001015237143e181231f2d05060398f9700021f0c00285b901f6032a091c0030002113c69780fb01961f5c39481ed233902a608f8eb502423c240eb808f00d200b40788f99000a16e400180011966113c6978f9701de356c0548725033a1d4c7908eab171e3e6c28681e909764abc0758f9d05b249c2078c00500e60942061c073000a16e4001826d185246ac8984073800a16e4001819900e6371402c81bb036a3c8478481cf01863e447cb80ff041e1dcc3948c29024634ba061c0731b8a06ec79081b51e12073c0478199000a16e40018f9701fe083c3b987770e521f740788f9300da128c91e80c31a5e467cb7980cb09a20c2c7ab805b1f0d030e7cb80f11f26128c0398dc503763c8400285b90006066407f800108a6030c7cc40f198f201cc6e281bb1e4206d478481cf000a16e400181991f2e03fc10787730e52000465996f31eae47ec23540cb88ee122c37a84ca80eb03bc0018d5b02821cac7cd8775041101ce03980751f2206640028d2f0b723e5c054c03d01de000c0308d5b08ee11ec3978f950fba51dc6d9849f1f3a1a24268407380e63e5c00280751f2202a400084531f3206642dc8003089e3e4c25180c380f220bc75a407983a226f428980790edd02a607a8f9680eb01d407780f100e634ba03ac199000a16e403a8f99015211447cb8f9309460a82054c199000634bc9428f9680eb01d475a819901520124001800100c220bc69740758092066400285b9000601d42898f93019606bc79089bd0ee21ccc06180a481973c2402481990152029439880838ec64eb203ac0490332020c3e0873700ea02947c980c388ee11f46314083833200142dc800320c61dd45c789bd1e1206bc790407592f23e5a030cd5b01de4a0a013c2d901d5002669780030106356c38f8ccd22823712002c02706963e4403088a5004a3ad403a8f99000a3e5c00485c114763c82002cf9706963e4400480751f32170479080c3000a3e6c25d81910a1a414a061c0030196030c25384a3098613140088f9d1f263e1c227871f1a5e358c393872d0e661e6462e831f241a3712004c34b1f2201d47cb8027001222d475a8149094612847c98f95089e026c008871f208a013c5774149800a3e6c00480751f320564286851302923e4a0acc00906963e44030802703223e4c0ac81d71e1206bcab74191800a3e6c0f4834b1f2201847cb800300020fb422784bb1a5e009407d80eb05b222dc7848121035e55b452e803882b301d47cc8f970006419c03c872502b21d646974159a2c600261a58f9100ea3e647cb800300023c8407f8009089e20bc7c98eb50a26128c0ff81d105b201e43b787d31aca329c93283c90d0e54647c340798f761d4c219801502b100267cb8f21000a3e6c1a58f9100c201d47cc8d2f00f200241848dc4801303fc0018001012a02dc3e1847709163e5404984a109961f5c3ea87290f922f7c8ce96f300123d5c2349141058250ec7c38415090a3e3a03ccd2f1f2e3c840028f9b06963e4403a8f99000606640a08dc5036a3c240e7924b00f22c5475a414181fe000c01e8d5b0e4e1ccc05293b508ee19b203cc0051f3601d4835845c800b009c0028eb5023e0d2c03c4005828206647cb80751f32000c0ef851106c234bc0d58753067a0564790800503210d8603a8f990a22052c7cb85bb0b260d2c7c8800306c105067cb80751f3216ec2c9834b1f220184013800302823c848248eb50a220cf40d58d2f06c3113c29d8a0e8357))))) (q (q (q (ReplayFast.packedGroup 6 0x47cb801501ea066406184a51f2612d4492845105b2439400440c38946538c28b875d0f8a497203fc00d000a393400181711b8a01fc2268f931f2e005407a81a703423c8478484531a5e20b439280751d6a12bc057c4311f3501d60939558801b01d4061800d0023113c7c8400d8022066403a800d1e1202bc7cd81db000a393408a812d1b8a3e6400192390e921d4c6788eb51f2e21c409b4011818604b46e2807500a202bc7cd800d1e123e640028e4d0006000405c848b18ce3e5c7c885bb09da05042ad85610a1a144437480111d6a22ac828819b1e4105060028e4d022a000c3fb87f521ea1d4c91c8cf103360502061c12d1b8a01d402880af1f363e640028e4d00023e4c28780c3017211dc2458f971f223584b9188da818702bc7cd8f991f260014726800d1e1204540968dc50006066406181711f2101d60578f9b08c201d47cb41419d6a04de86c8f20815f500c0968dc5004f123c2468536801b00347cd80270332556c01a905e804f3e5c7cc812d1b8a00347cd84b728f23e440028e4d0006009c75a811324721d243dd897900fb41cc7c94027801a3e6c0f784b701360004093927b06920f0c8ca400d9f2e04b46e28f9908c2001472680030b7605040ac81b11e42075409b80ff041e1dcc3b78777224a1f746788eb503d600347c8848b224e02bc237400d81fe16ec00181d5041e1ddc3ee87730e9a1dbc04d8461000a39340008977224e002c00680af004e01f20acc141025a37142308f9700ea3e642dd8593000a3934961848b091a3e4463384ed0ba629a20a0cf97025a37140cc846100ea4b0c246911d0cba14da03acd2f01f601d209bc5bd000a393400183e507de0fd47c88f9309da143c45d412d800a39340d6801481e3001472680a5834e005203acf991f2a00147268d2f007e000c7cb85bb094a464c69987250e5e1eec3ee84cb08ee02bc0528074815f1eec7ca84b509723e4c7ce850f0cce12c2052cf991f2e16ec69784a500060014726803f23261cbc3ee898480eb3e444c8846d1f2501868ec9192808b0adc14982e10d16277200ac003015e0054031812d1a5e01147c3871f27520aac0ad4045825a04dc1558d2f015e005403180051c9a029408a8f09012e044c75a800b022203c47cb80f5008a000c00080611ab611dc23d87291f2a0fbc44e848104763e6c7c284a500ea3c84183833b1f3a3e3c0f08c20825b02bc00a8063000a393405281131d6a045478481eb01e23e5c0228001209a114c7908f990b8204b4344868f1f3a3e1c52c82f51f2a07dc19c412d9f2e02bc00a8063000a39342278f930946114c7cc904d1e4201140ac812d03b10056078809d00023d5c00a82ab10a60adc10b8f86802b3e5c07a80051c9a01140518735226a02bc0a08057014a04547848097002a000c000904d08a6113c7908f991f26170495e84a3086a074c0ea86071f1e10547cd414181e2050409bcd2f00062172052c137014a11740028e4d008a000c0af80a5032234ba0adc2af22fa3e120a0c2ab013a00040a0821710a50296057844f1f2e02bc09b8f9902be0014726804500063e4c052847702b604e43a887fd2a5e3e6c28785bb0ab5056e7cb80f1026e057c05783ef014a11dc0ad81a90d120dba0d4cf971f26128c07a80051c9a011400184d1033b49443eb415b89d63e642dc84c702b502967cb8f93094604dc7cc815f01ea001472680450006000405281d90e6a1cec89a874d0fba04e426584170b76151c7908f9b08721c34347860705ea3e1a0afc1371f2e03d40028e4d008a000c7ca847b014a1cd43a68139015e000c0028e4d008a3e5c7cc8f9508f6018469780f5014a1cec3ee84a10996151c6168526826f04dc6978f9701ea00147268045013a000c3a5882c826f114c057cf971f22493c39a874d226a000c0028e4d008a02bc7cc8137000a393408981151d6a3c24a3a93c510de3e4a057d24f0e6a1d3407a84ed2472005405740f19f2e03d40028e4d008a000c0788f9902be3e44276924f015e1cd400a82ea82bf1a1c7cb80051c9a01140af8f9508f612840ec415f82be31e40028e4d008a000c0c8c48900c1057e07886871f2e001472680451f26128c0ec847708f63e541f784811f2e3e4c2518f990d0e000c0008f9b0b7634cc38e8d2e82b3128c0028e4d008a076423d8f9508ee03d400185c1194e1f643ba820f03aa12047cd414989460562078c0f1041a1a1c7cb80051c9a011425181491f22056623f81d88293114c078c6871f2e00147268045000634bc9428f911ab60184392872f08ee11ec3ee8f9500fe11347c983750006449c2578f211d6a556409380f0828f001472680030a1a14a4b9c8eb4828334bc7ab80031f0e2f245ed407f87de143404d80030002023422684531f2634bc5b88f9701f6356c25182470e4a1f5c3dd843308720054303807f09723ad42928f9b00ea3c840a091f680eb001472681a70b7e01d20a0c24105b2090c7c7407f800601fc83184a30136001472680010c2230aca718f211f1e3e6c3868481082a0bcc23b8f9d23c23e1a078c47f1f2203d40028e4d1e12068408a80450006000438e8d2f0e96464a068c0fd23bd030e4c88b2d247102de2868517278a3ad2008c011089e00447cb8d2f01f60014726803f0b72000c000844d23264114392872b0e5e00943a987750fba) (q (ReplayFast.packedGroup 6 0x3ad47c9850d0a2e144c7cd8f9900163c842e781e9000a393401f80091f2a3e4c1f584a900063e5c07d91930e4a1cbc3dd87af0fba5b0423484cd0cc625bc7ce400d9d6a00347cb40118f821f14831872f06224cc2006c477000a393408980091f2a3e4c1f5806d00163c840498003000211ec23c8dc51f2201745d593ed174a066478481d7001a03ec0808d2f1f0e114c15e82c71f323e147ab851320ce08cc924400d83ae001472681131f26002c79080091f2a00343aa91250eca2fcc0c782d90af23e6c0f485cb097e3e7417082e71f0e0af47c2400d83ae00147268f9300064cc42898f9908a634bc01f919301061c92005c00b1f2e16fc07f80091f2a12ac0028e4d000600447c9800d1f2201341f4847900e6132c69787d708a21ed444b8f98801b00447c980f11b8a002c7cb85bf03aa00147268001089a113c7cc8d2f001a048c009401181e237140058f970b7e03fc0ea80091f2a000c00083eb00223e4400d8f990a1e13cc3e091350eea1f5c028924a802300247ca83eb00163e5c2df80ff0956000c23c8073099634bc3eb8011226a13ca00dc0f11b8a002c7cb85bf01fe0754001800108a6091c3b987d700a2083a009c19925d5004600580050a1e02dc28b807d1f31003601f8bdf2296485a005c0091f2a002c2508f968017004c7ce80111f1e074c0068f991f3600247ca8093000a3934000800b1a5e00fc07b8bdf00b61cac1728775003601fc054400b800a39347cd80131f3a00040088f8f004e002c03382e5003607bc784819b022a07cc75a81d3001a3e640018f970b8221c403c85271f21002e0068f9900123e540028e4d00d2002c0368eb51f263e5c2278f9109da11e402140679f36004c7ce84bf00223e3c0e9800d1f3200247ca8093000a393400180010f8e1dbc0788dc5012a019c0cd8f0903de03ac17a8f87079a084c03fc5c11f2d019e0e980091f2a024c3e3876f0006492c7cb4013802603c46e2405b80ce016a009c0111f1e0bb40e9800d1f3200247ca8093000a39340098d2f00ce00fc07b805ba1ca2f7a009c0131f2200447c782ed001a3e642278f9300da3e5c0e980091f2a024c001800101fe17046d0923d0fba01460cc80cb25d5004e0068f9900123e540028e4d09da004c034800b1d6a010c23c8f96808700247ca83e9000a3934026800308121edc3a781390332066c16d4013801a3e640088f8f0026009e07f8f96802700247ca809303a60bb40138d2f07d2001472684ed009a000c3df873f25e21d343da913d0ede102423b847d1b8a014496195c503320aac06892391f0e004c9e9829d1f09009e03380f721ca010a008c00d1f323e6c0048f95000a393400180011f2e03c407f85c11b8a025420a8f9d002234bc01f807317be34cc7c887250e5e1a3402e87870fba3e1c06580bb27a6016c1558f851eae08cc14e4011801a3e647cb80011f3603c46e28095082a3e7407f80111f2600247ca83eb0d124e3c89a87d7194d00460008095082a3e740fa80091f2a12ec075875f05e63e147c3868d0aa20042006cf9b004e3e4c0048f95000a393400680a5010a1434292896300fe3ad2052c0051c9a00347c8804d00123e540138f9307d612a400185b90aea3e5c07f847909961f5c89a87b5090e102c30285f1024a3574177400d80123e540138f9307d612a403680051c9a000c00084531f2e34bc07f803f2326009412387250ece1eec21a8607082a3e3c0e994ad1f0a006c0f7800c810b009c7c880091f2a3e5c23c80ff1f26021478481ef01362b3c3eb9135090e25bc303409b804a000434786891f0e36047ce4085804a00247ca8f9708f203fc0028e4d009a0fac254806d0126000c0008115033600546e280a51df219cc04d8f871f3a3d5c17a84152e9a3e3c3d8910b0e163e141178084814b066c08a804d0339026e0048f9508f200045678ef90ce61a1c7c38f9d05ea0b1c19c402780123e540028e4d000611342908f911f2e11446978073185216e43928763060a00369088f088013001472680091e4200340528dc4801b009c0048f21000a393400180011f2e03fc23880e7096e3e6c00681d50b7e083c0cc819b017229fc784407fa0ca58f2006c07f1f22003400187730e5230a4697820d0ede000c03f8f910ee61ca46148d2f226a3e6c0048f21001a00146b080b7095e01f60818eb480133e5c03e800300fe3e440538d2f18521cbc3ee87250f761ca407d8067018600246e2800d090e049c75a955900ea079400f8f09011e026c0ed80ae8137128c04d80010f7e0b6407584b91f3a308433482e11f0a2b3c7c3847727a5049e251800d01860324001807f1f22029c6978c290e4a1d4c39480fb00ce0004a718f9b0b9e16843868f0905b2023c0eb87be81930014726811102260572061c07f1f22000c06187251852029c69740c38a1a01fc7c8800d0f761d4c6b08f930a42051c7cd40a7814e002603f8f91000a3934004850d018603247c98f97002a03d423f8d61094606640d091351e121f5c42c85b08193030c228800c8187002404e807f1f2200340018d2f01de030c2908f9b028e418c14140c39a5e143403f8f91001a001472680031f2620b439287bb0ea649740648b392662310a004c0051c9a002478481a10029002600680751d6a10c47cd81df000a39340898069011a01fc7c8804d0006) (ReplayFast.packedGroup 6 0x14e201fc0b105a5009e549824f160d006e01f8bb480272a9c3bd80871249002e857802b1542002c00090af0ed600ac5da860b0c12009400286e500121b1438f828f1aa235642218013127615044988d9708bd004e372823d070208fa005c0250d8a002c2f28009047204bc0028c09088e3192005c0092a7243749f993788013001400496df28d25b8432984210026002c00d8ccd14ce0594122401b80260024a3485e92dc2001400d88d3188e1a6a00dc013215e013c00496e1176a51a435d80050d8a2cdc00d80db01ba265c342866b0f25006e00494692dbe108447f90af00125b84a3486bb0d8a2cdc35e800b0d6a05948c4838480170014009800928d217a4b70827f00163332009c04f215e2a82004c95d009e42bc362800900362bec57e8ac7004e2ed42f18663002617fc30186bb0d7a1ad437e8cd315ae2b9c26c811d03164fa2009d0af12ba013c00d8027176a002420e8ad7158e100457d8afd0bc62a2457380130fca13642bd8a272882164c41887d1106e2bbc2c183a71575006e00d8027adca1b1401286e10f0217943b5869f05fe104c013800921160014afa83c10d7e0d541d14027920a51ca00dc04f215e30cc002801b0cf6003200dc009000a0cdcb4085410f26422c9bd953e801b003414b82931a5100366a682951ed90026857895d009e0014aa494992e22196c2008421082617742f28bb506fe003404e800900272bec57e8ac70fca198c413864a801b196caa497110bca0dfc0278bb50d6a1af4012971305aa0c0c14c800915f62bf456396ab0cc620a4877886310761a4471a86d10e0a131c2c983ad00360e7c45085690bb2078c5164009986619ec3c94005804a00340098421209a114c2278009215e1b1438e810b071e0e4c02880050dfa28c41f090ed1349004e00690af0726002430186fd19a62574a4c95c5215e013c2ff85e90d7a009c82591bb0086007c009404383963c12013c5e90bce013c06a80d702160424154846f2b8a2a9c0a18d7d115a24dc59040138c362712008c3e311e60f7a006c00d0012013c8578011004e17fcb7294990bd2311ca7c92f707ba004a013c01122020034004895d009e42bc21084530e3a042c08497132116009c37e83e30bb611d47dd8f631f620acc6e940278bfa4b945398b2504fd0046880800d0012257402790af0ed60044013904b0e3a180ca4c86fd19a6014c0218aa700b61c0c550405b8c360cda021cd7d001e2fb471e4027976a035406b810b0cfe1c0c0218ac7089e11b44ac400d80125b7c21080272095002602a8faf001201540068d1d20950036004800d004f042c9a7400d8012003402a88ff1822009c93a934e804f53bc004c00d00aa412c06788ff004e17ec37e8cd3182204c43b591ed220242bc5538008804f003402a904b019e04c43b590af089e21dc11d802700c2412c4ce804326f60e3a013d0af00aa412c1c9844f02621dac4ce804300c10036098876b00aa42bc362800d089e114c013805100b601848258391133a010a030c04f1769016e3628055001a113c2298051215e47a48f68a7880a300b40198d4a8087004401fc6090f9d009e00685f904e1006e5028aee801b04c40068b05006a1dac02a90af2202412c06b88d508de04c400ad101009e2ed40088959158e09a45df4013986611d47df400d806a00b40988055215e002c37281651116304c1c2400ba15e0e3a004c04f176a279c3198988800b180c2fe84210e3a033c47f400381aa0bd4b98400180163c84000847700263e440068f9700123e5423d8dc517560fb402e8003002234bc0028e4d007e03ec8c9872721ea06645d28f09022a04e427584250855000600180111a5e0014726803f1f2e03ec8c9872f0fba00247ca84a100023e640058f21099613342dd8f9b03d2026a009c0011f32001472680111a5e00fc0048f95000613b40638f968003001472680111a5e00fc006800b1e4200247ca8093000600042268f971f2203ec614807308f200941f48d030e4a1cbc2f987af0fba3d5ca848e171df219cc31c8f871f3a212c83a84bd04823e6c7c7859b022d0046006844f00223e647cb800d00123e540028e4d00063e4402683e908f213b420487b70f66013c2b0855d0b721434112401188a20036009800b1e42066400a8dc51f2e003400880fb003500460048f9500223e4c4b187c50e5e004c0058f21033200546e2800d000a3934001908f003743646974013802200347c9800b1e4200247ca80051c9a000c7cb801320a234bc01f80fb00c1004e7cb80111f2600247ca8cb30b72004c00d8dc501ea11ec999401ba5860634248898680273e5c0048f951f2612a400d8d2e8023004428680130019006e0058f2100123e540028e4d000600fc07d807323263e4439787dd099611dc23d8bab1b89004e0058f2103ca00046358222802314340058f21001a00247ca80051c9a000c0cc80111a5e00fc00980c900ea3c2405f85cf1f363e5c0ed857901f63fa2009c45d002314340058f210c7e00367c9800b1e42000475a8011001a145c2898f9b1f3248140cc9101002a3712006c00d1d6a00247ca8f9312c60014726811300123e541f584a9000600043de87c10f92418c23494e3171e30ac7cd8f091f1e025c20a83992875004675a8f9300123e540028e4d000634bc01f80130022258a009cd2f001a))) (q (ReplayFast.packedGroup 6 0x7563178b8a83a341143198b91214e07441e986b50c5e2e2c00294690ca6016c138969520ba315a0e8c6331722429c35a86b912060e741cf81950c5e2e2c72888d110ed073ea9e93b0816f02dc34c41cd826a01320d6d10100aa34120d5c54f1509067e6808eb7089e182c7734187830e12640cf81770b4d06a676281751a91061e0c3893505220a2c71b419f8932530a0cec19d05120a4c78f419d9e320a3478b419b982e1bba0c8c2030109063e2a78426831b1bf485540e181c206c44b541718a8e185200bc0170a1505ae5488135145d057e190804c82bb59044ae91ed02b9014654f80512c9e0144af984010b3e194c28685450c021f844009083022e2802028c6530a8a15cc30087e100a210048418a9080a3194c28680510c0503fe32980ff152242943d140e183c603820aec6711861056e09a8af4818f04a406341598bda33920aac1d72d9105260278bba828f1b4c55c4141865e22f209ccbcf0e1d01c62b28070826f01240a44131843e0ee49bd8a2b22a24f1c1538563067104be1af86a9270d04b62f286c50cb6552403f8a6112be0d24224412585761a7205fc9a3104a51c405f405b824a016c0938785174d049e093805b29a204aa093ca97024e18f45d44127824a3abc5d0865b152e049c36d94471816429a093c6331745016e0278ba9215e09ac0938b6b172a118c02d8ba71712224c9c18af6824f2a5c02d8ba7024e2e8c31c82051741016e1358125024e2e8c5ac805b174204b45c4812b2432486c2a28b7b2b5604bc5ca889316d62bdc8568db0825f55a433b95f104c904b6857812b809e2ea202dc12717460494aa4812b171204bc857805a8257049c5d181250cae59245bd95f3080213c4b70890f22aa2ea490c8c0d126226e49a74127824e00ac5d48a970c6618bc5d38ba1215e2e2408b826b0bc619ac0954117a15e045c4ae412b84d62dac5618b94824f04ac0938ba9215e224a095c12717522d645a283b10dae555c42f88610fc21e8440d8a970c6618bc134835d174e2e841ad86a7215e2af45598b8916f61ad47288401210609ac289866b0c1d049e31a8a96824b027c526412389be2be208dc3291619045e20d820500a1045613480012a7e29da080c3930f5903860d886ca80db199461c4067856a4c2a026c103009a01b455e89d8809b040c03389df135642bc3198115009901b6033806d13bd019e0708067022e278432a887b02460134b2088c12b35019e070810301fe276403389db0c5e26aa07fc005215e0132070c0e10206273c55e810081c33134081405b8726002a026c9d113ae274c5eb8c2709ae013409289d901c213bc3f086010cae016c4a040e18d0e135c369887910ea100c2038405139e1954ab486010cc21f846b98c39112a4d9c430886502361fbc40a94a90b8a128c07f84cd0fae4494388884f0bc20382092c9d30ca618043f090830802511c02896de809b277c09289d113a6309c5eb89d700da11dc26b86d310f221d44ec8205196e276c2ee866726a209ac30a842f112a217ca3581550fc221041f4936706860134b73412593a2274c61389d7139e131c07d8c3880b71e1402d4067822e278436d80670dde2742033c11713c21b6c4e795bf13b2275c202811713c248642a290af00ce274c5eb86610da636c485187e1085a20443008e870c46171432b85ed03f22504a68889e8247045c85789e0823b56fc5fa86f6822f1ba408141158ce2276a081c04f13c104064ec89ab020218bc4ed41019356276408089df0c76278436d92190dde19c485780670a8a27444eb89d317ae198420286d32ce2428c3ef87e1085a40ac30086231316438c32b96d0820326ac31c89d881f7199413540f5ad4a438416840eb92da529c1f040cba2ea0e3a064c0c9095612cc80740c9a01a12b480a40c786ca05b205fc9b90d2d02f650e8a2880ff4ef42fe4005800a194c9a780c900fe47a422996de80ff031c4f88005269e194c34a80eb289a16e447a80c90aea03d405e804f0ad21b1403f8d571bce289c05f8295051e1b9c7bc80011c3205ac094812b2a064fba03fc0c713e200149a7865301d651342dc88f5019215d407a80bd009e01fc06389f1000a4d3c32980eb289a16e447a80c90aea03d40278569019503d6198804f02860aac3438d7d1cd6399c2528025127a007c01a80b9209611cc03f8ce71cca00f423d843681d7001432980c90aea03ac078c785072503ae00280c70ca603242ba944d01a3013c78240cb8eb62cbc050891481870d2458840058186001432980cb01a2194c07381ef03ea4d3c8c396e105760e82068d4ef018619140028653033e10540f78ad52dc202541d040cb8c8a09ca061c5a9000a30f42d5865304e61a7408583c0800b233c3298695000a0f0406140c984ce1a52063c6530d2a02dc9a340c381b6037434240bf93fe27244d440b78ba2173413340af854e572a00dc38b003502a63628bfc812b08ec04a40a795fe2a2a052c9b31955026e4e089d8812f1bfc359839c812b0aa49e395728037006c0004087888e1b840a68565247d02162a7859f2cb9020e2c68cd280ff35f4435407d853e367203cc135167d01d602c8121036a04fa039c269000101b631c89aa80cf486c36d8671215e274485389d713a610142a2861480b7027c4cd4051a69e47a43298e512a960fe42f5404387ee) (q (ReplayFast.packedGroup 6 0x3e4033807d271625b4ab288931ea235b451f8f1480fb050c0e2804d00b6153c28690c31126248c05c406781f241140a7858f0b16050c0e2804d01ee016c2a7865d0a1a430c880807d2b0e486416b83d92aca01e40338b33112622ba07cc0f7153a071207bc65d2ba503ce4b696bb0ba903ae0ae82588177391c7b48a3d06261cf205cc50d0b5a35b46778d0117ae02860a9807880fb071428690c3220247b48f481db042e429a033c50d09ba1c544f640598a96153c5bd40498976215a01bc1432202458c5534007838a013401b80490a9e001c2c5814f079e2a5a003c037038a0134024854f00b6161428690c3053e486c5458153151e001c5178a950b4601645198a810142367c322877d0e3a270a02cc037038a0134024921b153613742a7805b0b0a168c54786c304d615eca4b8a9e8093012401b80070e82308c0e2850d218652e4026921b04fe2a2c54d815301723ada024c049006e001c0e2850d2186019c47e924d00b1019e0e28037009a0124079815300ce259c861850d00fa001c55e921b15322a6c283841f175634143158a9e80fb38447518bd30406069c880807d00b502e630586091dce4a4477b4067800e231a024c007145d00de0038a2f006e07140268ab1000e05ac0a190c3009a1434545805b02a6080c708896d1c6100de026800702d6050c0e2850d218600dc5488a8b145e054c9ef8e110b2605b40b7896d009101660e2850d218605b44b6820906d901261b685d5003e034c2c380b8806f01340e2854b1521001e02681c5000e00dc12f8ab08083430c0e2850d0b121a8c10f957122022f4a01bc58d006e141427c8c2e806f411409e804107aa06bcb4688e9006e21f2020c1c5009a001c2a7805b0b1a176a003c007157a001c90c804d038a430c5458a9b02a601040fa90a70d6a012402c8eb71c22182c30495fd1dce3bdc25e885680b33a8c099931b02fe44040cf8c07039501260e2850d218605b40b7803501a6039c4c64041a08a071402690c31516054c003850d07b225b410f8ec500b6013454887a301fe1a2c54f400783aa2a3c0038041190615c2020c049000e019c0ea80f90176013486181c50a1a010490c90a70d6a077c075805f2cce01640f640eb97a6440438e8d9d1dca11f44ba8eec8093001c03390c3038a14340ea8041243202ec026804901d62f045e981df0e3903ae2c68c8303b9012600380672186071428681d5008202ec02480c1aa865202024d219009a05140248bd280cf075490c80bb236200cc00f8035111e47e422f804983be412a020c16d13de0542003c0bb03aa01340e2850d21862a7c00388fd271652e40b6816f0d465aec29180eb0346070c01a80e501ce16248fc8d5f08de1a044b480411ad2191c532404182fe38847428e711cf620d473f400781f202ec0cc904521860f24751804107a63b1407e8067000e3ab4060910103820b143c48eba800f0f24861904501f20f4c05d8ea31d8a03f400382ab033243849158eb71a02070416e82cd045d001e1558ec5033203540558d9d01823ab42c08eb705ba44ac18e8007009200f43cb8ee5229a067c13740c19b3a3b1412691b514220b3a033c0f900ce2a7a020ca9f01f20104033c2591d5a097c77884c72e5d010654c80bb07c20cb407980f9009a071402091010e3a46ec6ce8c2f1dca55c4202847d1596019c5bd404181f2013405d83e103523ab4196804105563a8c76e81991a0203dc0e082cb057e36740608eba838302ec0268bd301f2075495092432bfa06940e08ee51b3a11f44488eec83530cb4a9e922b05922f4c95093b0808300ec8258d01008200f475682c71b39031e9c580c7073d054600f865081f30714026815301e7430c54540bba08a075402681c50a1a430c36183c907aa0f644b682150436087c05d820f02a6054455580f301f206fc0d89243058a0e8207cc1c50a1a430c822804d043e0f2436183d507b225b41078aab02a607e46968a9f010a2aba079caa5117201a415581990d8647b411281a901e633646f580f905be43a42618dfa835347b40d48e5d1f8206bcb7f92e71e1a3e2c11d877f1f6503ce07982d905ba0b7c2c08f9e81e703cc89590e9007a130c6b4420f8556066476e8ec505be083c75691ed1a020894117c8dd1b39089616683f2841f0b7c0cc804d234a367488081bb07e60b146808d83178902ee286896d0332013412c820f1d5a3b74762972f05be46946ce9101036202ec6808e93007603e404789d52002127c2ce85af1de9083e0a98a8a83ab1b0c84681fd1531074612c8e111c8e054c05341c5838a586454941c5a43242bc0ea90a70d6a07148579711041d07160e890af038a2b22111c0050b2107160269045218654e40e88abd028642bc0e283d912da47b440441c5a14e1ad432d85fb0826095455e9549208a430c0e88143215e085c5e981c50689085e32d86b50a4628dc8f4809907c230441cc95de8427050c0298ad283ab07545c6420f83a22b22106c04d030f2f4c1ec8186841305b4075801f2e8107fe810953b166901e64e58079148107de240853a830f061c27b41d1ac32074490c8b8c83eb0e9415841f3ad0233a20f6d5fd08be06945e085090bf907865688c9308bd077e06a80d7066635020eec09f0c36551a0e8d61903a1076e16b80551761074630290c30c662e440e8971f0ca6) (ReplayFast.packedGroup 6 0x139c0b2838d0ada15a42a280c10b260d341c98227267a0eb4015807d1afa38a2063c1650182139c8f880c70d8602ea063c16509ce02e437280c1071a00b400f84e7006a05948f8803314ea031c2b58392818f05942738add03de1b94a4940c1818200243728165018e15b41a6803307724dec1c282f705521e149b940c1803e00cc12e8035003e00b401986c50181031e37284e702ca47c43c540c18bee0c9205dc165069a00cc37281011a2102e66c78143083a1b1c0b286e509ce47c4576407d8e4601be100820680cf17942f4825507262c9202bcad9013d012622381588083324437f4007a43241140e2806f002e013402c90c30a1a0104291800707b241dc2d680b90b3e016a003c04100ce412c00380230092193a003d0c30082019c825802104fe008c0e2800700de013400b80592456015c2868acd01764a4403e40bb8082019c270407d88821862033d0c3038a001c037804d002e016402b850d01aa24644ce8281088218647d5828d1fa1015e03e80412202015c69681c500de005c026805921861434291800703be46ec0e880670dfa02ec31781dd121102ee03386fd008201f40ef90c3038a01bc00b804d00b2440402b8d2d0a1a148c8dd81d103ba5162033c04103be412c01181c50a1a0efa02bc1ad04b101068619045038a1434020806f002e015c033800703c2234c1ec89c301431e3402d4057838a143482290c300ae019e033845c80af0714286804100ae02ec0f980e3002e001c46980a10a1a234c86d845f08ba33a4b2892910182035c2a393ed085211047d189fd146902eeaa480bb009903065048633140d02ee0e2806f002e016402b80070a1a430c2d680bb123e35b205dc6190c660872050c017038a1434861953925da05b49d880ba80af015c03ed0a70d6a394432981c50a1a104c68e83be80bb05b44f792ec80af117c02b83ed08b9015e8228041002e117c0f090a70d72430c003842b0042017413f8d2d14b6234a00bc0570182005a02bc057002e163486190a709f21ae435a86db0536068c6cd807d22021c7483b91630822033cb37940903ea223c1cc824a80fb005c27c81a3027616346cd8411002e1634853829b0db61ad435c805700de001c0e2850d208a430c674845d01d2035c83080670496234c15f8ae10671015e00b858d00ae550c03e850280af005c06080632432097411c80170b1a09640e2850d00de001c853829b19060b2402b89c30a1a197c62b4057802e1634361825915a201040319219214e320c33d829b059248bc12e82392186071428686a300de001c8f6922b089e035c48c846f0cbe08447d0828d1e46371c75c8fab1f4a3ea40bd847b13f5005e02b80a1220201548f48abd1762215400b84f90a09031611e823b09ea4202050c05708be071428690c3214e1b6ca9c80a1157a54f40b6804d0177001c8228bd307b22022050c8550a0201f62fc924280af013402b85070142071428690c3297201bc0e2850d2186016c449854f1dea054c52082031ea201f407b4057a08a02ec1e9841f00ae29f409f405780ae430c82280bb018a001c0e283d3041a143406340c5a43254fa05dc0bb00de411486186c3214e13e436d892d13ca0a02033c6c32432019a05dc0c500af02840378007038a14348618523089e015c38e9219157a077c82680d502160a0405d865f05260842071c06f00b502ee003819d014201bc0e280bb00b616f457240bb959a3ab428b8f7a8143071428685ad00df01bc86181c50a1a02ec29191010b0a162402080e30b26191438e904b00461204026814301d622b4050815681d729145b293df1679038e07182190bb1038e03786fd01c6071428690450176440433885d907aa0f64110904d05ae200c00f802308965b6c0748d7481c702ec0e2850d23da48ac06980d70b6d02ee33881c50a1a270c2ec80bb0ce20714286904521861b0c11080e300ce200a071d04507b2031646980068177411403785850b12050c37e8671000e430ca9c80bb07b21a7445489090c661cf205dc1c50a1a176433889c280df176c3388007038a143482290c30d860f6405d94cd01c60314037806721b6234a062d0450176038c853829b07b2430c0e2850d01e619c406240e3946247b464040c5a08a001c0e290c308be17e40ff8284817702ec1108802817741141ec8671000e071428690c30d86019c037802315a24134469406f8092174a033c28101d238ca020c007038a143482290c3009a019c037858701d603cc07c804101fa44045188c6701c60574338959b2c82164c1ec80c50cf6594405d950115fe4f7cb9540bb817651540bb8b331d6103f607c9045009a430c0e2850d00de161c079800700ce03ac0c3867103fd03e6033806f01f20f3c0a140f9938e01be0e2850d0b5a1b0c62d806e81ef0714822804d00b6153c003850d07b2224c442406f838a4114026805b0a9e019c003850d218601bca5c8143184620e4211821301ee0f64428827b09ed03de2a788692a022bfc101888080df0714026805b0a9e1434861806f0a4601f444980b99d0a3bd40b98f5080fb0714822804d00b6153c003850d21860f6442891ed209a224ca478acc80df0714026805b0a9e019c003850d218601bc18d807c80df05b40b7803325da0394449827b00dd019e02681c50a1a430c07b805b0a9e053c2c7858b0286)))) (q (q (ReplayFast.packedGroup 6 0x552432d8323018a0e4c08092ff2bda007c1d1904b024a333447b8b231e6d03160028abd022e164200dc6bd0bca1ad436294a30bca1af441294710d6a1e1432d86970662136c1e1804f1566006a028c0050d0e014402d40c39a2a369a05ec3490cb602f400f825501862ad41d182d50162065a061c0c30bba02f412a804f2af651a42d2886d1709030e14c90ef018502f644c80bd11fe17741a490ef2af606541d1829901872d94135940b16f103061119746817b00ac05e86df170902f605e90ef10020d2436286c109aa2d945bf826b0bc62de42079032817b200444c804f170a2d940968b770ce22de4135942916f501460288a92815f02bc13140b99836199460e40af84a629aa035c65929b9005e00b806a8153005c0664093802e1f1a048c6e32ad609e430f408f98022fec9af8c04811b207cb38408ba5fa050a043c0871f7e1a3c7fb40878d121a2c7dd407d96f62fe42638c1c80eb131c0364049880a4d34b6b4039a8ba502a016c3d5044d005e027803911de005c4948039009200b447783a711c500b64d3808b00fa00b40468091280601d40438dcf08e200b4046809128fa37346da85bf00b5021e1cc8087038501d6016808b280611b4046807d0d861e6c239847107f6039c25c947d297e33040e1808f07362c0436d89172042224c03a408f811a02446e88dcf0e023722045c02d011a01f400780930122372c2ab83991bd2022ca3e8dbb011e37dc2d680a90796220a047c093011a37cc2df83cb1289022e016808d0126155c0488dcb073237a40c9808b0b66023c6fb97470e1206cc6eb8dbb079a250c2cc89448153024c0468173030236642928df4811f023404980911b963cfc2d98df90e0237da03ec08f005a155c0db807c811f00b4043847101ce12dc3cd847307f63304a5f808f038e1634afe408f836e5d1c05c80bd015d021ea3e8470805b021c0168657016a023c049809117d23c2c15e869c805b021c06080b500b6024c01680a88183023c0498983129a25f498f8599100a201c41488652aae24e41a4948907460eb416083710e0e298c48b402d811e024c0469301005a1f349c2897a817b030405e894c8183024c0469301005a1f343ff8970817b023c4be893906ae25ca05cc6c3012602444a2898113064c9c4148863246e24cc36f8349160102be04989550153254c3528950810f06e403ec6c305721bfa03acdc71bfe18346f740718aea001a024c2b913d100e649489070072001c2b988fa80730ae40038545011e024c04892f52b722014200882904d64c0c4899551288e245a017c16b009900b6049808d01224cec980402384164d2a00bc3a9114500564f18b728017002c00a822d045205340438163155a16ca00ac023002a005c20e86c7292e2392011c02d0092005420f8411007200bc01140398dfa002c00b80390092005420e926100e20b5c5d58a7880e30cbc472402f8066005420e841f04b900b60248015083e1074017802d018d0126641804880df460c16b4039802a107402488730cae002c20f84110aca137c03781a3024604ec44382a5007226c403a811a80df005c033c04f2bcd012600b8015083a2392021c04f175d005e2b2800b002e553200ac067055a010c02f85650f22498400584df0e82520c08f801508da07da00ad54d07222f3c3c882270aca498402480712a7255341c892610029019e2b296190086002c1c7823108bd01261908391044e013c05e806f1e61010e005807d2a9a002c03896730dfa4984156879100ce116c16a902100fa15943a0804908da12042378891008614ea024c45b009e012203ec067055a159419691bb08bd019eb3986fd0f224984156800b0aca0b5c96187c30f96034c87f9619071e057a024c38b176a25645638073177d010e06b882e807300e444397168047031401c400b80461b1c1a4800b00861b9426f894a80870ab43c8805f281a25842b284df1b5e47c2011c00b06921b9426f86c70086008c51c86c08047008c3c8841109be2bc403e813b0dca1b1c01c90cf09be008c5788791082201f409d80390086159400580cf0dca1b1c0249445188a110c9f580670e122392033d4c911c9012603380cf06921b94486926100461e4426f8af1082201f409d803900ce002c1a486e50d8e14cc9f583a3015e06d416a82cf0cae54643c7404380461e4420884df15e201f409d8043009200e2021c06716062442011c07d0aca137c01185031b3602e2011c07d0aca002c1a486e509be1b1c2c28501281a1d1405485ef00460fe40218b2b2ba102a62b284df23e2111cb3f845680fb1594930800b06921b9426f86c70c520304156940d03461bf420f807d0eda247407140678aca498400583490dca137c3638067281a02a431480c103461bf407140a98d8e1b941a484df00ce002ca068a3912c2048c9f5937a80cf159426f91f102ca0d243639395176e019c05481232bda5782054c56509be47c40b38165045a007406e813f0fc616ca033c629055a1bf420f876d0071002e1a4940d09be02a406786e50d8e34d420e8565283a1e44005927d292604e45b680d903d22a0c1f08066801710743c8800b069250342f484df0152196c06786e506fe304c06140b9817204fa071c5ef144600844cc40cf8ace1b9485340c7827e18a437e825d0ed9030620882ac80fb031c2b280b90dca) (q (ReplayFast.packedGroup 6 0x1b450c408b8082022c2ba9045011601042ba800711660e22045c003172e010400f808b0026001c2a28573170e016c449804d16f259545a1815309ae146c0fe87ed09ca2da2009c01316ad022e0098b5729a20102009c041215e004c5cb8041157a2de40458b430762006c5ce83c9170e01340a99153023a049a045c0130082022c00d8b968117004c5cb8041157a09ac5ce80410dbe2de433295bf215e0134045805a8027004c0208b431166205c0018097173a195c02d8041003e226c5708b6916f242bc5c3881d2ce1025e31c8a9481171e8c5c3407ba1c64d74b384013952a18bc5cc8041002650d2032c65717c5012e001846a8083013c5cf40378772027c99291510c360d249bd95e114b6357c0ca8131161100ce2a38a8480572f2c00d8bd0804b000c81b401f94960ea45ab804f173e001c2b985750ada01345bc805b00ba2e1a001c01f00061302009c35307920e22001d735009e000c050801307b20854053401380061b0c4f086fb0d8a1b1c00f804b04b202944d9801318ea479c01b8aa71afa323a009cca10d860e3c37d86c702fe00cc64781eb02c2022a001c6c30d8a000c4d9804b003d000e36186c50176009436180130df61b1436382590006029464283d9050e01ec5368af30aee32c2012c6c300261b1406980d702160434015832d004a013c4f089b3194231d4019817f00ca323a015c10d0216034c009804d0d860e4c6518d0b02fe00ac0328d3c80071b1435786ad0d86284cb40833900062392012c6c5280a22c412c4013804a026c00940338d8a1b1c0bf8179191a073c64c402b80663272012c041017e0dac04b83d90d8a1b0c01589e1004a012c12c89b3194232640bc817318ea41dc64740258d86025c02080bf00560dac1ec80130a1a1b1435784472b1a53d425f802504b24e244d98ca118ea326465786111959009601280970d66509c45840bf80821b14361802b014a02ee0259372814b1b1436182590149010605d80130d5e0104a3796dc808302fc24f80e70026111c0278097065a0c9c302850d0df61b1435786ad0d861b1c37c86b1071e278465e8c77014e10e43de87650182328c1eb8cb9018a32748f894f502ea1d0c25b8993008209d4afe81a501bd03160538199257605a464f811124d9030637d86f902fe05e402090ff193902fe0278097065a0c9cb9a86c311620e3c4f08c77014e08541ef8ca3250e05e464e40a78df61b0c36386f9028602fa04dc6af2db9025e04b809b014e012c37c80130d5e0bcc4a782752db9025e04d80a700962c7400986fb0d5e1be404b96a51e7e584a053c0a10d860e2c362825919561b3c0538b17076232e204dc09b014336fc5e3409b8d5a1acc361809b05e60bc4475409b803e012c9db90a927b2544c36282590df61b0c1c98d0b190a328c36780c10135007e36286c326e5004e00986c5003d00ce63b81791945007e36188e48027009405086f90026007c01991792a2500ce18b80c529e9007e050810b0026012c37c907922f2008400f8335087a4dec0b4401381ce039405086fb0d861b1c37c803320f2456c8808041002615fa019c04b018e440c01986ad0d661b0c06540c78d86059c1c78e18817f15fc02040a1817e0282062c4bd14d90286361804b0d8a09640508c84818305e40c2820b193a330cb9785250bad02fe36186c50096096419580330d5a1acc05d80bf176a27844d98c75195232ac9ee83d319420e140c28cb10a52182c65640bf809600ac05dc6c30d8a09641c78cab0143013c4d94033809602549f782f10d8a1b1c140827d004200cc0a280a118ea31dc04d836b27ba31c44628c72814300ac02586c50d8626cc4f08c851956323c0bf817507b20dac64b4095a3ca53e203fc555119500e601c940080bb04d4529403588c64d52018c59909b24b7200ec5c70e0d006e857801b29a2007402e8034803b00143298be100364d3c00e8030806b00143298be100364d3c018d4ed28d21ad40a086f0803b4d3c00d8abd000a47a497693b1003a4a541e994b1009900760028653012a2f841ce401ba69e0014329801b09b629cca2396e10842095a00dc6530036511c2f2807e80374d3c00293bb29dd002600383bc800b55243c280050d8a002400d80c52a921b1400287850012006c00e812d284e297c25f94ee803b1b1400287852a92002400d865b12320074a138272803b002400286c50f0a5524062801b8132007401880db1132028406c80dd0b690026aa487850cb61b1400d803511320d2458985e70bca00245fb90af01750026004801a806b006c004801b0182507c09680c7054602fc01a893c817f507c12a87850cb6221c05f82fa818f006c060865b024a507c3c289b1018b0d4449e40c184aa55243c286c506520aec4d886bf0d721af4b5380a107da150c33e833e814326c435e86b911f20bec06c83c680ff1b6c90c844d0c49006e00d96a70826196c03f85fd0f0a02845dc893d110e065409283a28143006cb438c15018201463c280668037196c35e801b073a0494028804f0f0a096c4ae80c12bcd014635e801b073e51c428f401b8d7a51c400d801f1279006e3c2801b000a031457085e501ce035c11586bd28e2179c32d88ff032a0e8c092869d09b641e41df857701420142062c7850036268c00280e701ae08ac362949701d2179435a86bd0d76) (ReplayFast.packedGroup 6 0x18e45c540318006001c026807100b602640138b67098e0274a68804116ee15140188a49014233ea056c0030132001c026807100b6009c5b384c7013a2a4c0208b770a8a00c452486391716511c050c65b013d027604c80aa804f000c013807100d9009e0018099004e027402e801b29a209ac0508b9101572e343198a92814301040508b7f152218cc5c140a180060134038805b0142295452886630f450286001804d00e2016c10180ab01762d243198b4c80bb000c026807100b602640208b8b16fa0174527409d80060134038805b004e0264020820529a22e2c5be8a4f01422d1a013c003013a010403895872abe55a402d804d02861984b188099004e1e8c52440278be2096404c8203026a01740138e3d07b2388a04ec00301320104038805b009a02745c88b8300ba295204ec09d0c7228bc055c00300e2016c026809900ba2a4a050c20301750276001804d008202645bb8a4700e2016c0c8826a813302d4001404788de011a020c0410005023e113863717b901165c88b61008a2d32041d435000501862d1806080cf353c7b782911f6d01960d7822680c7000c2b689ae80c3166450740098012000a02fd2190005015e2d68ff48023039486240038022000c068404f89ae1b4c3ce4043937604a40b440199bc63c440d08e668017002c02194330031010ea19800b0106034201bc1e90b65006600c80d08023000c07480030032010c04f8653043e00dc02780112811013e00c80430ca6000c04f826b00be062c00980df0292033432483af01c6164c28c40438006028200cc0570006010c00c854504be013a02fc0030159015e001809e80a31b4c68d95dd2641013e00180e8808f011c7f64011843e16241c783e30056041c16580108097378c7dd82b71ee9012676881731e65011e7fa85791e2101162a7859f076204ba020c573000d00160238044800700140018148800b1a1c002937280630ba485a93f6800b00140018149006209ac0a480df01ce04b40718039acc6004a018c0cf0c660182002cbad0006052402d801304d659dc06f93752c06034c135800501b2056c0814005acee010406f40038f0a019c3c280dd0cae000c025805b011e0364009800507420e740c583490d56036a002c00300261e1406e86570096023c06c805b04d6001402185df053200e406d86d5076200c48ac83412bb500e6001804900261e1406e86570096023c06c805b04d6001402185df291201940c5803901bd012600186570096015c13580050086177c23082e31b4e0ff41fa85932a0a51ac1cf83a12912018435c90a101b6368c36a882a807f050c113827728b238c2001c00300c61e14570806680071e1432b8003007e0b4416a809d06521db4027826b000a010c02f801317d201440588099078a49ac0c580d901be118c024409993622c5c35e8957110e0fb41ff405f8f0a019c0318003075a001413580430bbe017c1d1803f031a026a02fc3410692017a01fc04f049a09ac0028043002600fc0c580d901be13642fa403f8f0a019c001803f074602640588300813300141a7825c80bf004c5f580eb109a4b72027c0a500a1000e0558005008609ac14c83ad0006018436880b68007017c32b80990662000c03e83c2800700fc02f82bd073201440e18005038e16341ca8785075a018c14c826b00862fa4027800300260e2c4da80f30171013e00981330d9202dc37186e1071626d45f58819009d02de444806081570e6401f8b9b00a1017e3c2806704d6001402182a501320a64031803f075a195c02f82d7015602dc1e1869b0cc219dcb1f8061105204ac00988630e0d02de3c2865701ea0e2c38180ce80bf0b0412e805f018101f633b869480c7195c0258050807f079c01f83290f0a025a01fc0f100a2195c03182f90236532401f800501ed018e4bf80b703ce1e1432b80f9045651f408280c50cae0b4c1ca87851652001457080c301be2cac13581990d0e369c00980fd17d61b944ac806300fa10aa07ecff11fea355c6f3846508c600f40ec40f9816e079c3c296648187030c13240f783624a4a05bc657016e026a047cae10792019a027c04f011d03ce027973681d7013c12440e9809e5702073c04f1255038e0278b9281bf013c5ba40dd809e2d8a06dc04f169d03660278b8481a7013c52b40cf809e2a82056c04f015a42345d740cd81f60522065d6a504fe0e94b6540c9813e58c205ec785013d02be05780bc818f500400940c583ce1ce459340c185a60e640e140bfa01212a406440bb826a50dc2a587e8816b15b400340b38b32004a037c0b50cba01bc16b80b32a7a1baa057c899069202bc9c940b99fc63f7c2bc8f0e8007000c0fd40a780061872052c003131d0286001962c8137000ca4b4097800653f2045c00307ed01f600183f080db000c62d406b89aa15f2020cc4d0832162c020845920e61254a1c93728083162c88084e300d64dca015c0030dfd007e5ff89fb02a62ef2009c041215e010400f808b157a004ca68908d000e15d45c38041000e1514036801b0056016c3d1807d187100ae020801b005631443328c4e8057010400385450036167c01587ef10262e7481d8b688057167c020801b0be2025c04d86670056307438d909081372f348588c18812f198436980410036576421694a9017101b6020801b142e283450d89f5098e))) (q (q (ReplayFast.packedGroup 6 0x284005910108a606640078045012a00042288e5505123dcc09b8dc0808b00d4017802104fe1c0a017d42d2095003e008803501d200bc00740358006440402a91e9142900be05e8061009e078c35c839e801f013400186870142002c880845303321144007801b1e5a3cbc09b8db6801f398c00781371cc1006e02d8173041635ec044401181420234074802f008a000c0358143006a020c0088e290c66006a033c3a52a7e54e4033402f810603a40358143005e0044714801b0c5e031a008c0a1005e01ac016890900f2016c1348001074a0a040738f2b01820042017c14300d600bc0618e2881d302a405040e780f20ec407381cd00e902e618a8a9e8023004417e8fdc80c302e403040a786c6029a022c71700a1001e003804481cf001c52140e5800e5b1a01fc007007d02be00380ae8037001c38c40038036000a071c0072a15038600381c881bf001c07040dd800e273206dc00715b503660038b1c81a7001c5ec40d1800e2f1a067c0071291033600387208193001c4a040c7800e09da061c00711ed030600389ea817b001cb3240bb8ad6000a05cc007165102de0018007156502d6003947c816319c400140ad800e5a72055c0072d1502a62ba800281434114001409da14e000a04cc6df0005025e36e8002811f1b6c001408d8ae6000a044c007156d01ee0038b5480eb001c5a9406d800e2d42035c007044d018e0038b5c80af001c5b04051800e2a32023c00716b5010e0038b3a8063001c19b401d814a072c01580b126fd00560388047009a007403a8007008e0054018801d008601345a9820b002e16e47a6947d06920e7c0c980130b3216cc80c4043802e16e42a2834900da0e7c5b2818b002609ac2cc95a8803b001c0238031009a155400a806900862d542cf801d0b85010e0268555263200764088801003900ce003899e805b15b4001401d86920e7c0c580c6802b001c005801506d207c402140158026001c0238051002a00b41d6800b006601340d58b7716a6082c1b3801d00c500ce003800303160eb42dc89a3167e004c36a85992a4642ec61a94a510be2ddc2a288010dba01ac29e402d8006001c0268555075a00cc016820b16aa15b402b8ef0805b15540c585c910222004063401580f60eb402880470b72002c026802d035600c4003804d002a16e41a9826122023c0c7508a6f1a1d01ee02880470b72013404480130b721664a91807a8113001ca3e929f002901ee0038e811de605cc0ba8f4f135a35aa028c04d008e01441d681ab00ee04cc0348b77163e004a03bc0030aaa42bc5bb406380c62dfa028c047009a01442aa80758a9e2ddc034d0af000501460038003009a04cc02385b90062004c58f8b5304160d24a44805100ca2ddc2b68f4c80cb001c0324061800e4ac202bc1731cfd011e023805a809356fc0014047800622cc018403d9166000a018c0070712002a00cc00716a60ec459f40178062291a005c003215e41142ba80130016018402b400b8006002c6a993590079002e00b8f3300323fcc0bd81811da2399c08f8f5f0016599a00cc00300ea440400b84530ae615b400c80491cce014cb3395fd0286412c090940901ae432448c80470025006600180070ada01d488080171e663d7c9e281c30032016c1058a42802f005c025d3590005005e0018007021244048b1875723da412c38e8e671da23dd4010803b1fc205dc0898ff30aea1144113950b2cca3f9413d808907ce00047ec83590512005a01ec007000601dc0468f3300ea089ca858199011e378c034803d0d0e006ca1a82810002025c7dd807b0095025e00380032152025cba381e5037a19d2025cde31f760b744ee82ab04b2012a034c00700ee02347998075011e378ca858adb1f7601ec034408f800e089c0df81bb128e19d2046c00300ee06140bf8dd91fe6399c2b694b880d3000c0348ed112da484c73381830ada3fca034c0070006089c01e80ef00ee052c0be86751fe606bc788856d00d101ee03b9637052216047ba4069800e2b6c7dd81d7044e0664a3e806915562a8c54f830d062a028c3988763012605542cb90531fe901d60018575000650bc7f986f300ea399ca5c8ed102f605f46a991631e6501d60c0818302ee3ccc6a987571da101c600180070ae6066a02ed21b000501060038388806b001c39e808e8063001cabc40278da21b4c5c6401f8d0611bc3038959003e043a003c003004e00d40039435009e2dbc36f8b3d022a2a3a003c003006a009c026807100b601045b280310f46167c26b88f1000e15141c38b3d02a6063c8489153094e1fb43f987ef07660ed43f088010ec2204c0c480a90ed20eec009404f8de2000a01ac00300e200d4027801b017a0172027c00304d600c4038805b000e151403a800304d600c402680070a8a53445a686d9002500d6001826b006201c402d8041000e151401a807517061e14064403584d6000c01880070a8a36c43f088110fbe1fac038805b29a2101404684d70bbe0134369859f00f605c402785c32122171428d82ed03a619bc08c8235068e132447380a88063000c038805b0082009c04c80070a8a2ddc5b3803100362e2c202826b006a004a018c099172202ac0018099006210040208b77004e2d9c2028b8b00e2511c32d8b070756027c524403181322e440018099000e2a4c056844d0062) (ReplayFast.packedGroup 5 0x2c402d8639009600d41028b7d028e2e2c015802d007d012e038805b00b201da01ac037006202c402d8045041618e400d803500e22d945be8795015e204201ac20b006901160068037013a01c403a804900b600b403d804181f61e8a01dc545013900de038800d00ae2e0c024805b041600ca01acb1b002500ce607801280630324017c03d003500ae03f8012805301a403d401d8416145498c40158aaa016a006c0990035000600083530081001600280b1013e01aa002c00100be02c403580a5016a038c2a2808f03f201041a48005037a01948b18015013600aca4483a301b61a041b382990586188446985dd153e2994332864d10622a5c40a80b30b89001600080b100d601041a480330156029405a80e3005e07e400286fd0b1a004c0d9801d29120e8c1b383690e72031423888bf0d3a2b446498069006a2a7c0268015005229945608085157d0016000805f016201ac0208349006602ac0528199016a038c04781f9013600ac05680e10d02062c0f18925032a004c05e80ed003a11c402e8005011600340538031006b315c2cc805a80630004020802d069202b4009818b019e113467583ad0061003628e84e8800b000402083490556151430280910c46249c1b3836b00760e741618005153e003404087270e66028c48d805b0b321902006cd470d42016a002d707017e00345e18035052e1c04601800519b500d61768ebd01261cc438080a31bb500ce0dd80df037e02b2018c04d186a00a455f402f8002017c05880b50bca000c020802f089a0242017c0b10bca5a9c0644021ac0601ba00fc18b0f4e004a007c00f00d9007605a803680370104000401180222c2c5404011861e02e2007c4c700ad000602580a1005a1b34000400b873e004c0c58ac48003020c000804300a20044031400181d2003c02d8001151602842a2804d04161714407902b2aad0006050808d0016006c0008b7e803702840468b3e80170284016801b171a2d04000c00b0001006e074800b001e016c050802d009a322c40887e1281e04cca5880332955003e074800f00b500460658072801f0284016800b0b3e01ec5c68a931682000613483b100ce0002005c01101d24404007801f001647a406d810b01b2034401881c310ce063400e400b805e008413f805501d2007c00780a108a6013c35a80970bfe16b4381804d153e002c074808701a6133c00d8e0b2afa2aaa017c00f0142412c22880d501ae0a043418607010e2eca00fc00f0142002c8808453002203a40299163005a0234228904b2cce2c64afe80d501ae2464088812104fe5024864801e801f003c0299079005d003e00880350d0e)) (q (ReplayFast.packedGroup 4 0x2ddc00183a900262924b4a88cb2d223d2a003c003041615142cf85c5101e40ac9a14003800e000c05880c88007014400180470c5e018a003c0070007000c0004007808e00240388075015200b4000804d00b601ec32b86010f461f8433096712ad201b2000c04d00d201c4000802f000e004402d83ad001e00540058074802b0004017805b0022001c00780150082015a00ac001005e016c0088007001e0eb4005c20b0692002a007c071075a01ec5bb820b003e5222003c05b0032001c0078015076201ea00ac04100b5003e0218b410416021413540018002003a008c071002a01645bb400f80e2003c015802500b62e0c2aa801d00d22e42007c0710056009402d800f002e04d42aa801d00d22922007c07100560094007803100b6004403a8029003b454c0b993628023004410583d10f5620540118012801f0094018806900e2016c00e800f093a036c010401d835601ec00e83191525003e03884c7001e2d9c5b2820b26c900c600d809900750096012803d0199009605d8025007a2d02012c26b004a00f45a6803916790066038801880570034024807100b600ac56f80311522014454d855504161b44019c7a9002500c6038802b00b600c45bf80dd006500c63198036805701c4058804500b6082c0158033152100ae0388031006e) (ReplayFast.packedGroup 2 0x1003601c40038069000a000c01e804d00b603941d38b0f160e256c3d14007805e013402d865700d20014001820b001a02742a28027000e2e344ad8032800b017c2a2826b00d202c4001805b011e013410580c90cae01f405b8005000e0d2453d8da700e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43682 : (runProg 6 (evenMask 217) (s43682,get4 s43682 0) p43682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h63 h64 h76 h84 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,Z7778,(R u1 Z3 1)⟩,⟨Z770,(R Z4859 u76 76),Z770,Z770⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨Z2611,Z7037,Z2611,Z2611⟩⟩,⟨⟨(R Z164 u36 36),(R Z3998 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z968 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6062 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7164 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4279 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5195 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z6760,Z2180,Z2180⟩,⟨(R u63 Z3231 63),Z7301,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z559,(R Z4659 u117 117),Z559,Z559⟩,⟨Z1391,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z6892,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R Z7558 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z4884 u76 76),Z804,Z804⟩,⟨(R u100 Z1754 100),Z5769,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2661 u116 116),Z7064,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,(R (R Z4058 u26 26) u90 90),Z267,Z267⟩,⟨(R Z1049 u29 29),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1981 7),Z6294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),(R Z7197 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4303 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,Z5266,Z1206,Z1206⟩,⟨Z2220,Z6799,Z2220,Z2220⟩,⟨Z3337,(R Z7413 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4744 u76 76),Z657,Z657⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5397 u26 26) u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2411 63),Z6920,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3575,Z7615,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z4937 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),Z5800,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z7088,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4150 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R Z5141 u84 84),Z1108,Z1108⟩,⟨(R Z2024 u104 104),(R (R Z6550 u28 28) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7242,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4438 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1235,(R (R Z5318 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2240,(R Z6829 u28 28),Z2240,Z2240⟩,⟨Z3385,Z7468,Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R (R Z4768 u26 26) u76 76) u90 90),Z696,Z696⟩,⟨Z1585,(R Z5473 u109 109),Z1585,Z1585⟩,⟨Z2472,(R Z6949 u28 28),Z2472,Z2472⟩,⟨Z3647,Z7701,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4989,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z5853 u117 117),Z1871,Z1871⟩,⟨Z2825,(R Z7129 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4190 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),(R Z5163 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z7266,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z531,Z4584,Z531,Z531⟩,⟨(R Z1366 u28 28),(R (R Z5349 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2268 u36 36),Z6866,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3439,Z7500,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5619,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),(R Z6995 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3708,(R (R Z7743 u28 28) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R Z7818 u104 104),(R u1 Z7 1)⟩,⟨Z776,(R Z4865 u76 76),Z776,Z776⟩,⟨(R Z1734 u36 36),(R Z5748 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u52 Z2620 52),Z7042,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4014 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u52 Z974 52),(R Z5071 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨(R u52 Z2884 52),Z7173,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1187,(R (R (R Z5200 u26 26) u90 90) u109 109),Z1187,Z1187⟩,⟨Z2187,Z6779,Z2187,Z2187⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4683,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5383 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6896 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z7581,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R (R Z4899 u76 76) u117 117),Z808,Z808⟩,⟨Z1758,Z5776,Z1758,Z1758⟩,⟨Z2665,(R Z7072 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z271,Z4100,Z271,Z271⟩,⟨(R Z1072 u117 117),(R Z5093 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z6350,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4307 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,Z5274,Z1212,Z1212⟩,⟨Z2224,Z6805,Z2224,Z2224⟩,⟨Z3353,Z7440,Z3353,Z3353⟩⟩,⟨⟨(R u30 Z664 30),(R Z4749 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5401 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2432,Z6925,Z2432,Z2432⟩,⟨Z3613,(R Z7624 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4943 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5814,Z1805,Z1805⟩,⟨Z2738,Z7092,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z315 7),(R Z4161 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R Z5148 u84 84),Z1115,Z1115⟩,⟨Z2045,(R Z6610 u104 104),Z2045,Z2045⟩,⟨Z3018,(R Z7248 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4450,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5322 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2245,Z6835,Z2245,Z2245⟩,⟨Z3412,Z7475,Z3412,Z3412⟩⟩,⟨⟨(R Z703 u94 94),(R Z4782 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z5479,Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z6973,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,Z7715,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3939,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z5014,Z926,Z926⟩,⟨Z1894,(R Z5864 u117 117),Z1894,Z1894⟩,⟨Z2832,(R Z7133 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4254 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5172 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u109 109),Z6739,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3071,Z7275,Z3071,Z3071⟩⟩,⟨⟨(R Z540 u76 76),Z4598,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1373,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1373,Z1373⟩,⟨(R u100 Z2273 100),(R Z6874 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3446,Z7518,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R Z4828 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5629 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z7003,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7751 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7827,(R u1 Z14 1)⟩,⟨Z782,(R Z4870 u76 76),Z782,Z782⟩,⟨(R u100 Z1740 100),Z5756,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2651,Z7049,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4026 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z982,(R (R (R Z5078 u26 26) u84 84) u90 90),Z982,Z982⟩,⟨Z1968,(R Z6130 u28 28),Z1968,Z1968⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7183 u104 104),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4290 u26 26) u90 90),Z387,Z387⟩,⟨Z1194,(R (R (R Z5204 u26 26) u90 90) u117 117),Z1194,Z1194⟩,⟨Z2196,Z6786,Z2196,Z2196⟩,⟨Z3321,(R (R Z7357 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z625 u29 29),Z4702,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5387 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2396 u109 109),Z6906,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3534,(R Z7589 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4908 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R Z5790 u109 109),Z1782,Z1782⟩,⟨(R u52 Z2671 52),Z7078,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z290,(R (R (R Z4126 u26 26) u84 84) u90 90),Z290,Z290⟩,⟨(R u30 Z1081 30),(R Z5118 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1996 7),Z6386,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7214,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z436,(R Z4338 u109 109),Z436,Z436⟩,⟨Z1224,(R Z5290 u109 109),Z1224,Z1224⟩,⟨Z2232,Z6811,Z2232,Z2232⟩,⟨Z3372,(R Z7447 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z680,(R (R Z4758 u76 76) u84 84),Z680,Z680⟩,⟨(R u63 Z1560 63),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6929,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3632,(R Z7633 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R (R Z4947 u26 26) u90 90),Z887,Z887⟩,⟨(R u100 Z1853 100),(R Z5820 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7104,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),(R Z5152 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2055 u36 36),Z6723,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7252 u28 28) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z500,(R Z4523 u109 109),Z500,Z500⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5341 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2252,(R Z6841 u28 28),Z2252,Z2252⟩,⟨Z3420,Z7483,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5485 u109 109),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2493,Z6981,Z2493,Z2493⟩,⟨Z3677,Z7727,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3979 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R Z5033 u109 109),Z941,Z941⟩,⟨(R (R Z1921 u109 109) u117 117),Z5962,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 Z2840 63),Z7148,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4269 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R Z5178 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6745,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7283 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z545,(R Z4607 u117 117),Z545,Z545⟩,⟨Z1378,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨Z2280,Z6884,Z2280,Z2280⟩,⟨Z3470,(R Z7523 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z748 71),(R Z4835 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z7021,Z2560,Z2560⟩,⟨Z3722,(R Z7756 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R Z7843 u104 104),(R u1 Z18 1)⟩,⟨Z794,(R (R (R Z4879 u76 76) u109 109) u117 117),Z794,Z794⟩,⟨(R u100 Z1749 100),(R Z5763 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2657,(R Z7058 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4032 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1023,Z1023⟩,⟨(R Z1973 u104 104),Z6178,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7192 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1200,Z5219,Z1200,Z1200⟩,⟨Z2210,Z6793,Z2210,Z2210⟩,⟨Z3326,Z7400,Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4733 u76 76) u84 84),Z652,Z652⟩,⟨(R u93 Z1487 93),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2404 63),Z6911,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3550,(R Z7593 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4916 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R Z5794 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u52 Z2679 52),Z7083,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z295,(R Z4131 u84 84),Z295,Z295⟩,⟨(R Z1099 u54 54),(R Z5122 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2019 71),(R Z6534 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7224,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4359,Z462,Z462⟩,⟨(R Z1231 u84 84),Z5310,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2236,Z6815,Z2236,Z2236⟩,⟨Z3378,Z7458,Z3378,Z3378⟩⟩,⟨⟨Z687,(R (R Z4762 u76 76) u84 84),Z687,Z687⟩,⟨(R u93 Z1580 93),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,⟨Z3641,(R Z7690 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4982,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5838,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),(R Z7118 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4180 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5157 u84 84) u109 109),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z7259,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z515,Z4566,Z515,Z515⟩,⟨Z1358,(R (R Z5345 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2261,(R Z6847 u28 28),Z2261,Z2261⟩,⟨Z3427,Z7494,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5608,Z1649,Z1649⟩,⟨(R (R Z2505 u104 104) u128 128),Z6988,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3692,(R (R Z7736 u28 28) u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z155,(R (R (R Z3987 u26 26) u76 76) u90 90),Z155,Z155⟩,⟨Z961,Z5039,Z961,Z961⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨Z2858,(R Z7158 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4274 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5185 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z6753,Z2164,Z2164⟩,⟨(R u126 Z3204 126),Z7295,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z551,(R (R Z4634 u109 109) u117 117),Z551,Z551⟩,⟨Z1386,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1386,Z1386⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨Z3491,(R Z7528 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z758,(R Z4853 u76 76),Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5709 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z7026,Z2605,Z2605⟩,⟨Z3727,(R Z7763 u28 28),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7787 u104 104),(R u1 Z4 1)⟩,⟨Z771,(R Z4861 u76 76),Z771,Z771⟩,⟨Z1720,(R Z5730 u109 109),Z1720,Z1720⟩,⟨(R Z2612 u116 116),Z7038,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z165 u36 36),(R Z3999 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z969,(R Z5060 u84 84),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z6070,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2876 u127 127),(R Z7166 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4280 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z5197 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2183,Z6761,Z2183,Z2183⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7302 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,Z4663,Z561,Z561⟩,⟨Z1392,(R (R Z5379 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z6893,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z7561,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u76 76),(R Z4886 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z7068,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,(R (R Z4059 u26 26) u90 90),Z268,Z268⟩,⟨(R u93 Z1051 93),(R Z5089 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1984 7),(R Z6310 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z7198,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4304 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1207,Z5268,Z1207,Z1207⟩,⟨Z2221,(R Z6801 u104 104),Z2221,Z2221⟩,⟨Z3341,Z7420,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z658 30),(R Z4745 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5398 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u63 Z2413 63),Z6921,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3609,Z7619,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4939 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),Z5802,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z7089,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4152 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,(R Z5142 u84 84),Z1109,Z1109⟩,⟨Z2032,(R Z6554 u28 28),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7243 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4439 u109 109),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1250 57),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,Z6830,Z2241,Z2241⟩,⟨Z3386,(R Z7469 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R Z699 u94 94),(R Z4774 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1590 93),Z5475,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6960,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,Z7702,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z921,Z5005,Z921,Z921⟩,⟨Z1879,Z5854,Z1879,Z1879⟩,⟨Z2826,(R Z7130 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4191 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5166 u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z7267 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z532,(R Z4590 u109 109),Z532,Z532⟩,⟨Z1369,(R (R Z5350 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2269,Z6868,Z2269,Z2269⟩,⟨Z3441,(R Z7512 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4803 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5621 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3710,(R Z7745 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3754,Z7819,(R u1 Z9 1)⟩,⟨Z777,(R Z4866 u76 76),Z777,Z777⟩,⟨(R Z1735 u36 36),(R Z5753 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u52 Z2623 52),(R Z7043 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨Z194,(R (R Z4018 u76 76) u109 109),Z194,Z194⟩,⟨Z976,(R (R (R Z5073 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨Z1957,Z6098,Z1957,Z1957⟩,⟨(R u52 Z2885 52),Z7177,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4286 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1189,(R (R Z5201 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2188,Z6780,Z2188,Z2188⟩,⟨Z3317,Z7337,Z3317,Z3317⟩⟩,⟨⟨Z599,Z4684,Z599,Z599⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5384 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z6897,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u76 76),(R Z4901 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R u52 Z2667 52),Z7075,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z287,Z4104,Z287,Z287⟩,⟨Z1076,(R Z5095 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7205 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4308 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,(R Z5281 u117 117),Z1217,Z1217⟩,⟨Z2226,Z6806,Z2226,Z2226⟩,⟨Z3355,(R Z7444 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2434,Z6926,Z2434,Z2434⟩,⟨Z3618,Z7627,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R (R (R Z4944 u26 26) u90 90) u109 109),Z859,Z859⟩,⟨Z1817,(R Z5817 u109 109),Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),Z7096,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4162 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R (R Z5149 u84 84) u109 109),Z1118,Z1118⟩,⟨(R Z2052 u36 36),Z6713,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7249 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z493,Z4458,Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6836,Z2246,Z2246⟩,⟨Z3413,Z7476,Z3413,Z3413⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4784 u26 26) u76 76) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1609 30),(R Z5482 u109 109),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2481,Z6976,Z2481,Z2481⟩,⟨Z3670,Z7719,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,(R Z5021 u109 109),Z935,Z935⟩,⟨Z1898,Z5866,Z1898,Z1898⟩,⟨(R u63 Z2836 63),(R Z7134 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4261 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5173 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z6741,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7278 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4602,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1375,(R (R Z5366 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2274,(R Z6875 u104 104),Z2274,Z2274⟩,⟨Z3447,Z7519,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4829 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5632,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z7005,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R Z7753 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7829,(R u1 Z15 1)⟩,⟨Z783,(R Z4873 u76 76),Z783,Z783⟩,⟨(R u100 Z1741 100),Z5758,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2652,Z7050,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4027 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z983 52),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1969,Z6138,Z1969,Z1969⟩,⟨Z2908,Z7184,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4291 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R (R Z5205 u26 26) u90 90),Z1195,Z1195⟩,⟨Z2198,(R Z6788 u104 104),Z2198,Z2198⟩,⟨Z3322,(R Z7358 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u93 Z628 93),Z4704,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5388 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,(R Z6907 u28 28),Z2401,Z2401⟩,⟨Z3545,(R Z7590 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1787 u36 36),(R Z5791 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u52 Z2673 52),Z7079,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z291,(R (R (R Z4127 u26 26) u84 84) u90 90),Z291,Z291⟩,⟨Z1082,(R (R Z5119 u84 84) u109 109),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7216,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z440,Z4343,Z440,Z440⟩,⟨Z1228,Z5293,Z1228,Z1228⟩,⟨Z2233,Z6812,Z2233,Z2233⟩,⟨Z3373,(R (R Z7448 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z682,(R (R Z4759 u76 76) u84 84),Z682,Z682⟩,⟨(R u63 Z1571 63),(R (R Z5409 u26 26) u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6931,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3633,Z7639,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,(R (R (R Z4948 u26 26) u90 90) u117 117),Z897,Z897⟩,⟨(R u100 Z1859 100),(R Z5821 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),Z7107,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4172 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R (R Z5153 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2056 u36 36),Z6724,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7253 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z503,(R Z4539 u117 117),Z503,Z503⟩,⟨Z1341,(R (R Z5342 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2254,(R (R Z6843 u28 28) u104 104),Z2254,Z2254⟩,⟨Z3422,Z7485,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4790 u26 26) u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5488,Z1637,Z1637⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6982 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3689,Z7729,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3980 u76 76) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,(R Z5034 u109 109),Z942,Z942⟩,⟨(R (R Z1922 u109 109) u117 117),Z5970,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u63 Z2843 63),Z7152,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4270 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R Z5180 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2160 u58 58),Z6749,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R Z3120 u128 128),(R Z7284 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z547,Z4611,Z547,Z547⟩,⟨Z1379,(R (R Z5370 u26 26) u90 90),Z1379,Z1379⟩,⟨(R u100 Z2282 100),Z6885,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3471,(R Z7524 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z749 71),(R Z4836 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z5638,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2576 52),(R Z7022 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3724,(R (R Z7759 u28 28) u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R Z7845 u104 104),(R u65 Z19 65)⟩,⟨Z798,(R (R Z4880 u76 76) u109 109),Z798,Z798⟩,⟨(R u100 Z1750 100),(R (R Z5764 u109 109) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2658,Z7061,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4034 u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1974 u104 104),Z6182,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7193,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1201,Z5244,Z1201,Z1201⟩,⟨Z2212,Z6795,Z2212,Z2212⟩,⟨Z3327,Z7407,Z3327,Z3327⟩⟩,⟨⟨Z653,(R (R (R Z4735 u26 26) u76 76) u90 90),Z653,Z653⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2405,(R Z6912 u104 104),Z2405,Z2405⟩,⟨Z3551,(R Z7594 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z4919 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z5796,Z1791,Z1791⟩,⟨(R u52 Z2681 52),Z7084,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z296,(R Z4132 u84 84),Z296,Z296⟩,⟨Z1103,(R Z5125 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7234,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4362,Z473,Z473⟩,⟨Z1232,(R (R Z5314 u26 26) u90 90),Z1232,Z1232⟩,⟨Z2237,Z6817,Z2237,Z2237⟩,⟨Z3380,(R Z7463 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z689,(R (R Z4763 u76 76) u84 84),Z689,Z689⟩,⟨(R u93 Z1581 93),(R (R Z5415 u26 26) u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2459,Z6940,Z2459,Z2459⟩,⟨Z3642,(R (R Z7692 u28 28) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z913 u84 84),Z4985,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5844,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u126 Z2816 126),Z7121,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4182 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5158 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6728,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),(R Z7260 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z517,Z4568,Z517,Z517⟩,⟨(R Z1362 u28 28),(R (R Z5346 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u36 36),Z6857,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3428,(R Z7496 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u94 94),(R Z5613 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6989,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3694,(R Z7737 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z3988 u26 26) u76 76) u90 90),Z158,Z158⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,Z6042,Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u127 127),Z7159,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4275 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z6754 u28 28),Z2166,Z2166⟩,⟨(R u126 Z3205 126),(R Z7297 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z553,(R (R Z4635 u109 109) u117 117),Z553,Z553⟩,⟨Z1388,(R (R Z5375 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),Z6889,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z7548,Z3498,Z3498⟩⟩,⟨⟨Z762,(R Z4854 u76 76),Z762,Z762⟩,⟨(R u65 Z1703 65),Z5715,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),(R Z7027 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3729,(R Z7765 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7809 u104 104),(R u1 Z5 1)⟩,⟨Z773,(R Z4862 u76 76),Z773,Z773⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨Z2613,Z7039,Z2613,Z2613⟩⟩,⟨⟨(R Z166 u36 36),(R Z4006 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),Z6078,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7167,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1183,(R (R Z5198 u26 26) u90 90),Z1183,Z1183⟩,⟨Z2185,Z6768,Z2185,Z2185⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7303,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z564,Z4665,Z564,Z564⟩,⟨Z1393,(R (R Z5380 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u126 Z2386 126),Z6894,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3506,(R Z7568 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z806 u76 76),(R Z4887 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z7069,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,(R (R Z4060 u26 26) u90 90),Z269,Z269⟩,⟨(R u93 Z1054 93),(R Z5091 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1986 7),Z6318,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z7199,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4305 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1208,Z5271,Z1208,Z1208⟩,⟨Z2222,Z6802,Z2222,Z2222⟩,⟨Z3351,(R Z7434 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u30 Z660 30),(R Z4746 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2415 63),(R Z6922 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3610,Z7620,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z4941 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),Z5809,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2731,(R Z7090 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),(R Z4154 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R (R Z5144 u84 84) u117 117),Z1112,Z1112⟩,⟨Z2038,(R Z6558 u28 28),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4443,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u57 Z1251 57),(R (R Z5320 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨Z3388,Z7473,Z3388,Z3388⟩⟩,⟨⟨(R Z701 u94 94),(R Z4775 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1591 93),Z5476,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6961 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R Z7713 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z922,Z5012,Z922,Z922⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨(R u63 Z2827 63),(R Z7131 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R (R Z5167 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z6737,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7268,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,Z4593,Z535,Z535⟩,⟨Z1370,(R (R Z5363 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u100 Z2270 100),(R Z6869 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3443,Z7513,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R Z4807 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5623,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6997 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,(R (R Z7749 u28 28) u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7820,(R u1 Z12 1)⟩,⟨Z779,(R (R Z4868 u76 76) u109 109),Z779,Z779⟩,⟨(R Z1738 u36 36),Z5754,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2632,Z7044,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4021 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z977 52),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1959,Z6102,Z1959,Z1959⟩,⟨Z2888,(R Z7178 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4287 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1191,(R (R Z5202 u26 26) u90 90),Z1191,Z1191⟩,⟨Z2189,Z6782,Z2189,Z2189⟩,⟨Z3318,Z7349,Z3318,Z3318⟩⟩,⟨⟨(R Z620 u29 29),Z4688,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5385 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),Z6898,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7585,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3805,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R Z4904 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,Z5781,Z1765,Z1765⟩,⟨(R u52 Z2668 52),Z7076,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z288,(R Z4124 u84 84),Z288,Z288⟩,⟨Z1077,(R Z5096 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6374,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),Z7211,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4330,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,Z5282,Z1222,Z1222⟩,⟨Z2228,Z6807,Z2228,Z2228⟩,⟨Z3357,(R Z7445 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4753 u76 76) u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1553,(R (R Z5405 u26 26) u90 90),Z1553,Z1553⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6927 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3619,Z7629,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z4945 u26 26) u90 90),Z864,Z864⟩,⟨(R u100 Z1846 100),(R Z5818 u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4164 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1121,(R Z5150 u84 84),Z1121,Z1121⟩,⟨(R Z2053 u36 36),Z6718,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3021 57),(R Z7250 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z497,Z4459,Z497,Z497⟩,⟨(R u121 Z1277 121),(R (R Z5324 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6838,Z2248,Z2248⟩,⟨Z3415,(R Z7479 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z705,(R (R (R Z4786 u26 26) u76 76) u90 90),Z705,Z705⟩,⟨Z1614,(R Z5483 u109 109),Z1614,Z1614⟩,⟨Z2484,(R Z6977 u104 104),Z2484,Z2484⟩,⟨Z3671,(R Z7723 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z5026,Z938,Z938⟩,⟨(R Z1919 u109 109),(R Z5869 u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2838,Z7146,Z2838,Z2838⟩⟩,⟨⟨Z334,(R (R Z4262 u26 26) u90 90),Z334,Z334⟩,⟨(R u7 Z1149 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z6743 u104 104),Z2151,Z2151⟩,⟨Z3107,Z7279,Z3107,Z3107⟩⟩,⟨⟨(R Z543 u76 76),Z4604,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1376,(R (R Z5367 u26 26) u90 90),Z1376,Z1376⟩,⟨(R u100 Z2276 100),Z6878,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3449,Z7521,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4832 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5633,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z7016,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,(R (R Z7754 u28 28) u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z7831,(R u1 Z16 1)⟩,⟨Z787,(R Z4874 u76 76),Z787,Z787⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨Z2655,Z7054,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 Z986 52),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z1971 u104 104),(R Z6150 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7188,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4292 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R (R Z5206 u26 26) u90 90),Z1197,Z1197⟩,⟨Z2204,Z6789,Z2204,Z2204⟩,⟨Z3323,Z7392,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z631 93),(R Z4711 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1484 93),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2402,Z6908,Z2402,Z2402⟩,⟨Z3546,(R Z7591 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R Z4914 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1788 u36 36),(R (R Z5792 u109 109) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u52 Z2675 52),Z7081,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z293,(R (R (R Z4128 u26 26) u84 84) u90 90),Z293,Z293⟩,⟨(R u30 Z1084 30),(R Z5120 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2016 71),Z6438,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,Z4350,Z453,Z453⟩,⟨(R Z1229 u84 84),Z5296,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2234,(R Z6813 u104 104),Z2234,Z2234⟩,⟨Z3375,(R Z7449 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z683,(R (R (R Z4760 u76 76) u84 84) u109 109),Z683,Z683⟩,⟨(R u63 Z1572 63),(R (R Z5410 u26 26) u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2452 u127 127),Z6934,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,(R Z7646 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,(R (R Z4949 u26 26) u90 90),Z909,Z909⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5823 u109 109),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u126 Z2812 126),(R Z7113 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4177 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),(R Z5154 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7254 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z509,Z4543,Z509,Z509⟩,⟨Z1352,(R (R Z5343 u26 26) u90 90),Z1352,Z1352⟩,⟨Z2255,(R Z6844 u28 28),Z2255,Z2255⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1638,Z5489,Z1638,Z1638⟩,⟨(R Z2503 u128 128),Z6985,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3690,(R Z7734 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,Z5036,Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),Z5974,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2848,(R Z7153 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4271 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6750,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3121 u116 116),Z7287,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨Z1381,(R (R Z5371 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u100 Z2285 100),Z6886,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3472,(R (R Z7526 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4851 u76 76) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5639 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7023,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3725,(R (R Z7760 u28 28) u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,Z7850,(R u65 Z20 65)⟩,⟨Z799,(R (R Z4881 u76 76) u109 109),Z799,Z799⟩,⟨(R u100 Z1752 100),(R Z5765 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2659,Z7062,Z2659,Z2659⟩⟩,⟨⟨Z247,(R Z4038 u76 76),Z247,Z247⟩,⟨Z1046,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z1046,Z1046⟩,⟨(R Z1976 u104 104),(R Z6194 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7195,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨Z2217,(R Z6796 u28 28),Z2217,Z2217⟩,⟨Z3328,Z7408,Z3328,Z3328⟩⟩,⟨⟨Z654,(R Z4741 u76 76),Z654,Z654⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5394 u26 26) u90 90) u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2406,Z6913,Z2406,Z2406⟩,⟨Z3559,(R Z7596 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z4921 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),Z5797,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u52 Z2684 52),(R Z7085 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨Z297,(R Z4138 u84 84),Z297,Z297⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7239,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4430,Z484,Z484⟩,⟨(R Z1233 u84 84),(R (R Z5316 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2238,Z6822,Z2238,Z2238⟩,⟨Z3382,Z7464,Z3382,Z3382⟩⟩,⟨⟨Z691,(R (R Z4765 u76 76) u84 84),Z691,Z691⟩,⟨(R u93 Z1582 93),Z5459,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2461,(R Z6941 u104 104),Z2461,Z2461⟩,⟨Z3644,(R Z7693 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4986,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5845,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),Z7124,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4184 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5159 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z7261,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z518,Z4570,Z518,Z518⟩,⟨(R Z1363 u28 28),(R (R Z5347 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2266 u36 36),(R Z6858 u104 104),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3430,Z7497,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5614,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z6991,Z2507,Z2507⟩,⟨Z3696,(R Z7738 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z162,(R Z3990 u76 76),Z162,Z162⟩,⟨(R Z966 u84 84),Z5042,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z6046,Z1931,Z1931⟩,⟨(R (R Z2873 u117 117) u127 127),Z7160,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4276 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5190 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2175,Z6757,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z7298,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z555,(R Z4639 u109 109),Z555,Z555⟩,⟨Z1389,(R (R Z5376 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z6890,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,Z7549,Z3500,Z3500⟩⟩,⟨⟨Z765,(R Z4856 u76 76),Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5717 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),(R Z7030 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3732,(R Z7767 u28 28),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7812,(R u1 Z6 1)⟩,⟨Z774,(R Z4863 u76 76),Z774,Z774⟩,⟨Z1732,Z5738,Z1732,Z1732⟩,⟨(R u52 Z2619 52),Z7040,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4010 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z973,(R Z5070 u84 84),Z973,Z973⟩,⟨Z1955,(R Z6082 u104 104),Z1955,Z1955⟩,⟨Z2878,Z7171,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,(R (R Z5199 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2186,Z6772,Z2186,Z2186⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7304,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),Z4667,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1427,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z6895,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z807 u76 76),(R Z4889 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1757,Z5774,Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z7070,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,Z4086,Z270,Z270⟩,⟨(R u93 Z1060 93),(R Z5092 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),(R Z6330 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4306 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,(R Z5273 u117 117),Z1210,Z1210⟩,⟨Z2223,Z6803,Z2223,Z2223⟩,⟨Z3352,Z7437,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z4748 u76 76),Z663,Z663⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5400 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2423,Z6923,Z2423,Z2423⟩,⟨Z3611,(R Z7623 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z4942 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1799 100),(R Z5812 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2735,Z7091,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z314 7),(R Z4156 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5146 u84 84),Z1114,Z1114⟩,⟨Z2044,(R Z6566 u28 28),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7245,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4446,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5321 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2243,(R Z6834 u104 104),Z2243,Z2243⟩,⟨Z3390,(R Z7474 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),(R Z4781 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1604 u127 127),Z5478,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6968,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3661,Z7714,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3923,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,(R Z5013 u109 109),Z924,Z924⟩,⟨Z1893,Z5860,Z1893,Z1893⟩,⟨(R u63 Z2830 63),(R (R Z7132 u28 28) u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4253 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R (R Z5170 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z6738 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3069 u127 127),Z7274,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z538,Z4594,Z538,Z538⟩,⟨Z1372,(R (R Z5364 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2271,Z6870,Z2271,Z2271⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R Z4808 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z5626 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z6998 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7750 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,Z7822,(R u1 Z13 1)⟩,⟨Z780,(R Z4869 u76 76),Z780,Z780⟩,⟨(R u100 Z1739 100),Z5755,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2639,(R Z7048 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z980 52),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1960,Z6114,Z1960,Z1960⟩,⟨(R u52 Z2897 52),Z7179,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4288 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1193,(R (R Z5203 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2194,(R Z6783 u28 28),Z2194,Z2194⟩,⟨Z3319,(R Z7354 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z621,(R Z4696 u117 117),Z621,Z621⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5386 u26 26) u90 90) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),Z6900,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3525,(R Z7588 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R (R (R Z4905 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨Z1779,Z5786,Z1779,Z1779⟩,⟨(R u52 Z2670 52),(R Z7077 u104 104),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z289,(R (R (R Z4125 u26 26) u84 84) u90 90),Z289,Z289⟩,⟨Z1079,(R (R Z5098 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6382 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7212,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4334,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5283,Z1223,Z1223⟩,⟨Z2230,(R Z6808 u28 28),Z2230,Z2230⟩,⟨Z3359,(R Z7446 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z679,(R (R Z4755 u76 76) u84 84),Z679,Z679⟩,⟨Z1558,(R (R Z5406 u26 26) u90 90),Z1558,Z1558⟩,⟨(R Z2449 u109 109),Z6928,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z877,(R (R Z4946 u26 26) u90 90),Z877,Z877⟩,⟨(R u100 Z1848 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7103,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),(R Z5151 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2054,Z6720,Z2054,Z2054⟩,⟨(R u57 Z3022 57),(R Z7251 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z499,Z4462,Z499,Z499⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5325 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2249,(R Z6839 u28 28),Z2249,Z2249⟩,⟨Z3417,(R Z7480 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1620 30),(R (R Z5484 u109 109) u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2487,Z6979,Z2487,Z2487⟩,⟨Z3675,(R Z7724 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3978 u76 76) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z5027,Z940,Z940⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 Z2839 63),(R Z7147 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4263 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5176 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6744,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7280,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4606 u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1377,(R (R Z5368 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u100 Z2279 100),Z6880,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3469,(R Z7522 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z746 71),(R Z4833 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z5635,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z7019,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,(R Z7755 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R Z7834 u104 104),(R u1 Z17 1)⟩,⟨Z788,(R (R Z4876 u76 76) u109 109),Z788,Z788⟩,⟨Z1746,(R Z5761 u109 109),Z1746,Z1746⟩,⟨Z2656,Z7056,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z989 52),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R Z1972 u104 104),Z6174,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7191,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4295 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,Z5212,Z1198,Z1198⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,⟨Z3325,Z7398,Z3325,Z3325⟩⟩,⟨⟨(R Z647 u109 109),(R Z4716 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u93 Z1485 93),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2403,Z6909,Z2403,Z2403⟩,⟨Z3547,(R (R Z7592 u28 28) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4915 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),(R Z5793 u109 109),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u52 Z2677 52),Z7082,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z294,(R Z4130 u84 84),Z294,Z294⟩,⟨Z1088,(R Z5121 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z6454 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7223,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4352,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1230 u84 84),Z5298,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2235,Z6814,Z2235,Z2235⟩,⟨Z3376,(R Z7450 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z685,(R (R Z4761 u76 76) u84 84),Z685,Z685⟩,⟨(R Z1574 u29 29),(R (R (R Z5412 u26 26) u90 90) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6936 u28 28),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3637,(R Z7688 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4950 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5833 u109 109) u117 117),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u126 Z2813 126),Z7114,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4179 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R Z5155 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6726 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z7258,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z514,Z4554,Z514,Z514⟩,⟨Z1353,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1353,Z1353⟩,⟨Z2258,(R Z6845 u28 28),Z2258,Z2258⟩,⟨Z3425,(R Z7491 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R Z5604 u117 117),Z1640,Z1640⟩,⟨(R (R Z2504 u104 104) u128 128),Z6986,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3691,(R Z7735 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z3986 u26 26) u76 76) u90 90),Z141,Z141⟩,⟨Z958,Z5037,Z958,Z958⟩,⟨Z1924,(R Z5990 u28 28),Z1924,Z1924⟩,⟨Z2857,Z7157,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4272 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5184 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6751,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7289,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z550,(R Z4630 u109 109),Z550,Z550⟩,⟨Z1384,(R (R Z5373 u26 26) u90 90),Z1384,Z1384⟩,⟨(R Z2291 u76 76),Z6887,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3475,(R Z7527 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z754,(R Z4852 u76 76),Z754,Z754⟩,⟨(R u65 Z1700 65),Z5650,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z7024,Z2596,Z2596⟩,⟨Z3726,(R (R Z7762 u28 28) u104 104),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,(R Z4883 u76 76),Z800,Z800⟩,⟨(R u100 Z1753 100),Z5768,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2660 u116 116),(R Z7063 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z266,(R Z4042 u76 76),Z266,Z266⟩,⟨(R Z1047 u29 29),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1977,(R Z6254 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7196,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4301 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1205,(R Z5264 u117 117),Z1205,Z1205⟩,⟨Z2219,Z6797,Z2219,Z2219⟩,⟨Z3333,Z7412,Z3333,Z3333⟩⟩,⟨⟨(R u30 Z655 30),(R Z4742 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5395 u26 26) u90 90) u109 109),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z6914,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3560,Z7601,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4934,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),Z5799,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u52 (R Z2687 u36 36) 52),Z7087,(R u52 (R Z2687 u36 36) 52),(R u52 (R Z2687 u36 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4140 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R Z5139 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2023 71),(R Z6546 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4434,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1234 u84 84),(R (R Z5317 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2239,Z6825,Z2239,Z2239⟩,⟨Z3384,Z7465,Z3384,Z3384⟩⟩,⟨⟨Z693,(R (R Z4766 u76 76) u84 84),Z693,Z693⟩,⟨Z1584,Z5462,Z1584,Z1584⟩,⟨Z2463,Z6942,Z2463,Z2463⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z915 u90 90),Z4988,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5850,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2821 u117 117),Z7127,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4189 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5160 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z6733,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7262,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4582,Z519,Z519⟩,⟨(R Z1364 u28 28),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2267 u36 36),Z6863,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3437,Z7498,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5615,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3997 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z967 u84 84),Z5054,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R Z2874 u117 117),(R Z7163 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4278 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z5193 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z6759 u104 104),Z2177,Z2177⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7300,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z557,(R Z4644 u109 109),Z557,Z557⟩,⟨Z1390,(R (R Z5377 u26 26) u90 90),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6891 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,Z7554,Z3501,Z3501⟩⟩,⟨⟨Z769,(R Z4857 u76 76),Z769,Z769⟩,⟨Z1706,Z5720,Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z7035,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3733,(R Z7777 u104 104),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43682 ok43682)
