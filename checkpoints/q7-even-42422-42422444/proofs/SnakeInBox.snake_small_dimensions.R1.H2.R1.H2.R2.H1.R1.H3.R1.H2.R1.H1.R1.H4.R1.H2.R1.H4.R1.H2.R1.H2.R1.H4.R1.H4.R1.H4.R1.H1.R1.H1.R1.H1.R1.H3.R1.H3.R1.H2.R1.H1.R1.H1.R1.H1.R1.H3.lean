import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 1071965570347876384) (lf 90117)) (node (lf 127005875298467) (lf 131948912394280) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101141137) (lf 1008916274808094792) (lf 15101141137) (lf 15101141137)) (node (lf 16577781943) (lf 134702925594656) (lf 16577781943) (lf 16577781943))) (node (node (lf 13490004101) (lf 1080980466318344203) (lf 15973417070) (lf 13490004101)) (node (lf 11216124826914795094032) (lf 112162400469046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 1035945568885227606) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 1130507971886301232) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 13423050824) (lf 14161191059) (lf 14161191059)) (node (lf 106115624272048) (lf 123158724870216) (lf 106115624272048) (lf 106115624272048)) (node (lf 193520556769312) (lf 137997836353544) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375445) (lf 1130534362850115672) (lf 3375445) (lf 3375445))) (node (node (lf 120956816359564) (lf 100067101294632) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035937878814244998) (lf 109964048711752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826572574799) (lf 1130507970007253012) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441023) (lf 90169349013516) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335431) (lf 15435874315) (lf 130852890460196) (lf 1335431)) (node (lf 1342130966160039946) (lf 15302230116) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 1130494776941264932) (lf 2007277) (lf 2007277))) (node (node (lf 1207006482650996746) (lf 1117015861950873696) (lf 8191264204709729747014) (lf 1207006482650996746)) (node (lf 12282388627) (lf 105565330948150) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 117656200757334) (lf 123709622509769) (lf 123709622509769)) (node (lf 3309863) (lf 138001864130628) (lf 3309863) (lf 3309863))) (node (node (lf 954848892909928580) (lf 123158188490848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 126458065109076) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1130512367248523272) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 81372987424776) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 13422362664) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125705) (lf 116561118478420) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317723713584) (lf 1130496975025029142) (lf 202317723713584) (lf 202317723713584)) (node (lf 126454307283046) (lf 8781442893991406600212) (lf 126454307283046) (lf 126454307283046)))) (node (node (node (lf 4630618117) (lf 109964048269323) (lf 118758396592166) (lf 4630618117)) (node (lf 792728653582860428) (lf 954873083708735560) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237829) (lf 1117004866230616140) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293443) (lf 1130496976098770982) (lf 3293443) (lf 3293443))) (node (node (lf 647215) (lf 117658213859368) (lf 647215) (lf 647215)) (node (lf 105015777091735) (lf 963870381855916086) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843240136) (lf 9150612004428334268512) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3391797) (lf 1130522266477199422) (lf 3391797) (lf 3391797))) (node (node (lf 10134659209) (lf 112160656048204) (lf 10134659209) (lf 10134659209)) (node (lf 125907571876035) (lf 16643981402) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365639) (lf 137998104789004) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539303) (lf 90169080578056) (lf 3539303) (lf 3539303))) (node (node (lf 11208532131) (lf 12885639208) (lf 11208532131) (lf 11208532131)) (node (lf 112163810721930) (lf 123158188081248) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007267) (lf 16442900502) (lf 2007267) (lf 2007267)) (node (lf 9329000488) (lf 7305703369191469744150) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 8781541988576371720240) (lf 73735)) (node (lf 11879702699) (lf 1026938374328189014) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215151174) (lf 9150593983432754987092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 16845684774) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 126455381196902) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 13423345736) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 1117019159479009382) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162439) (lf 1130522267014070342) (lf 3162439) (lf 3162439))) (node (node (lf 1270031589404983306) (lf 136349911810138) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 8412670172895966150788) (lf 16107044970) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 16442818572) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 999900281473581064) (lf 3424627) (lf 3424627))) (node (node (lf 94569074278532) (lf 1080980466318344232) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758931085) (lf 7896161336625625464904) (lf 13758931085) (lf 13758931085)) (node (lf 2007253) (lf 1130512368456482842) (lf 2007253) (lf 2007253)) (node (lf 105565330522123) (lf 12349292570) (lf 105565330522123) (lf 105565330522123))))) (node (node (node (node (lf 548871) (lf 14227767307) (lf 7453232293481722200100) (lf 548871)) (node (lf 1035927981061849222) (lf 131949851967528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123158994157712) (lf 9150611991234194735176) (lf 123158994157712) (lf 123158994157712)) (node (lf 206716307161176) (lf 134703462531104) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 106507) (lf 1008923973604081750) (lf 8781623061066245931070) (lf 106507)) (node (lf 106114751766673) (lf 125356540198966) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 117656200626262) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277083) (lf 1130512369932877872) (lf 3277083) (lf 3277083))) (node (node (lf 7748434236364146507923) (lf 1278042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953518256) (lf 136352864600136) (lf 12953518256) (lf 12953518256)) (node (lf 123709958095064) (lf 1130494775062216712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490133) (lf 16443621486) (lf 3490133) (lf 3490133))) (node (node (lf 4228128799) (lf 116559775957032) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1008918479602712652) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 1103500665894404116) (lf 69826438324303) (lf 69826438324303)) (node (lf 112159246352395) (lf 96766418878476) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1597579) (lf 868363) (lf 972878685722574886) (lf 1597579)) (node (lf 783720904639398026) (lf 16644407416) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134419) (lf 9150548943038434689100) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 138001058660388) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 95118293049477) (lf 126453166194790) (lf 118760544075846) (lf 95118293049477)) (node (lf 303125) (lf 900819987072614454) (lf 303125) (lf 303125)) (node (lf 14564384969) (lf 1035951066443415642) (lf 14564384969) (lf 14564384969)) (node (lf 3162411) (lf 138002266783818) (lf 3162411) (lf 3162411))) (node (node (lf 10256777044239291965458) (lf 131954281513072) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 46734143692867) (lf 14228111444) (lf 46734143692867) (lf 46734143692867)) (node (lf 195719848542276) (lf 1130522262853320712) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490145) (lf 82472499068936) (lf 3490145) (lf 3490145))) (node (node (lf 1297089471455674384) (lf 737320) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564270217) (lf 117660629942358) (lf 14564270217) (lf 14564270217)) (node (lf 16175194289) (lf 138001058545686) (lf 16175194289) (lf 16175194289)) (node (lf 11543830568) (lf 107762072190996) (lf 11543830568) (lf 11543830568)))) (node (node (node (lf 9463472261) (lf 12886040666) (lf 107763548586026) (lf 9463472261)) (node (lf 1062946280693858444) (lf 1117002670294368328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 963886875604074580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 1130507971215212582) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 131951865233448) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 1008906378532306998) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275482) (lf 1080987063388291168) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 1130534361105285182) (lf 3359031) (lf 3359031))) (node (node (lf 14563860617) (lf 116558702395476) (lf 14563860617) (lf 14563860617)) (node (lf 125907840344261) (lf 15033253984) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 1130494775330652172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457387) (lf 7453232278088559411208) (lf 3457387) (lf 3457387))) (node (node (lf 11476983971) (lf 918844280247222312) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1080989267780304996) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 134700509429786) (lf 2023651) (lf 2023651)) (node (lf 100067101958198) (lf 7969849206241004863510) (lf 100067101958198) (lf 100067101958198)))) (node (node (node (lf 1122439) (lf 1026932874287022156) (lf 8781623053369664536624) (lf 1122439)) (node (lf 11745452199) (lf 1026943871886327904) (lf 11745452199) (lf 11745452199)) (node (lf 122610110881991) (lf 9150611997831264501844) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 138001058709546) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 12215091254) (lf 11879456909) (lf 11879456909)) (node (lf 1432179319744348190) (lf 1572954) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 105784551419033653416149022) (lf 1117024657037197418) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 16845946950) (lf 3293511) (lf 3293511))) (node (node (lf 87421711769747) (lf 123155772162144) (lf 87421711769747) (lf 87421711769747)) (node (lf 47834058006599) (lf 16107159664) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177957) (lf 1130488178797658132) (lf 16175177957) (lf 16175177957)) (node (lf 3408249) (lf 8191246156226359771144) (lf 3408249) (lf 3408249))) (node (node (lf 125355869642884) (lf 1117010363385823272) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 8855392028460266979400) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 16442933274) (lf 8121147479) (lf 8121147479)) (node (lf 1008906381149601846) (lf 882795691481792544) (lf 1008906381149601846) (lf 1008906381149601846))))) (node (node (node (node (lf 548899) (lf 14362435670) (lf 96768029491236) (lf 548899)) (node (lf 26940786663433) (lf 100067101884470) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1080973869248757832) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 134704670638112) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 1117010364392734806) (lf 8781541999571487998020) (lf 1155211)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244321) (lf 1130522265537675312) (lf 3244321) (lf 3244321))) (node (node (lf 1243039678052057092) (lf 1278058) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5033746499) (lf 13690945612) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 1130500272620437512) (lf 6778806339) (lf 6778806339)) (node (lf 3227993) (lf 6493884492663606050824) (lf 3227993) (lf 3227993))) (node (node (lf 6375596059) (lf 125355869110312) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 112163071967308) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192058031) (lf 1103512760522489876) (lf 132507192058031) (lf 132507192058031)) (node (lf 1278087) (lf 107761535320076) (lf 1278087) (lf 1278087)))) (node (node (node (lf 7158066364012550996100) (lf 16644104312) (lf 104464745218086) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 117660630483030) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 8855446073854818779212) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 1103490771363348516) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 8456585223) (lf 130855172161606) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 900819989488533558) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 125352782102618) (lf 15101272277) (lf 15101272277)) (node (lf 3309867) (lf 138003608961118) (lf 3309867) (lf 3309867))) (node (node (lf 10671546515) (lf 109961632497736) (lf 10671546515) (lf 10671546515)) (node (lf 55530505183301) (lf 14362165334) (lf 55530505183301) (lf 55530505183301)) (node (lf 195719848296484) (lf 16845438984) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 891787497707929608) (lf 3424613) (lf 3424613))) (node (node (lf 158336117121040) (lf 868392) (lf 158336117121040) (lf 158336117121040)) (node (lf 50032947060803) (lf 123158187999322) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 1130511268676403222) (lf 974931) (lf 974931)) (node (lf 1138728) (lf 8781559987581718446100) (lf 1138728) (lf 1138728)))) (node (node (node (lf 10000375941) (lf 136352327884920) (lf 122057199960106) (lf 10000375941)) (node (lf 4228259887) (lf 112161729790028) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 1008922871206723668) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 1130512369261789222) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 1409180) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925142) (lf 8412724203990356328502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1117015861346893920) (lf 15101304989) (lf 15101304989)) (node (lf 3162431) (lf 1103500669115629636) (lf 3162431) (lf 3162431))) (node (node (lf 14564139157) (lf 1008923974744932438) (lf 14564139157) (lf 14564139157)) (node (lf 125908377247941) (lf 15301689444) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 134702523580428) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 7453250292487068925960) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 1026932871938015272) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 126456723128422) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056403) (lf 1130494776270176282) (lf 2056403) (lf 2056403)) (node (lf 126455381057638) (lf 8781541974282720559126) (lf 126455381057638) (lf 126455381057638)))) (node (node (node (lf 1122313) (lf 963886874261880843) (lf 999907981276201030) (lf 1122313)) (node (lf 16040452263) (lf 125355869323364) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 1035944470984310868) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178773) (lf 1130514568553513002) (lf 3178773) (lf 3178773))) (node (node (lf 1450129) (lf 963870386285101110) (lf 1450129) (lf 1450129)) (node (lf 106115691372719) (lf 1572970) (lf 106115691372719) (lf 106115691372719)) (node (lf 15034212566) (lf 1130480481410842632) (lf 15034212566) (lf 15034212566)) (node (lf 3195211) (lf 1130525565817438282) (lf 3195211) (lf 3195211))) (node (node (lf 86871821664394) (lf 125354795581540) (lf 86871821664394) (lf 86871821664394)) (node (lf 98531217821732469624815622) (lf 963880284305670216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 1130493676355878932) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 8191327221019652587528) (lf 3506553) (lf 3506553))) (node (node (lf 56628540153895) (lf 131948912263208) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 8412679177889687191624) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 137999715434528) (lf 8523800631) (lf 8523800631)) (node (lf 1080963975456096310) (lf 11408850976) (lf 1080963975456096310) (lf 1080963975456096310))))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 107763145932836) (lf 1204357)) (node (lf 1333091880732491784) (lf 14228488276) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5704933395) (lf 1117002667207360584) (lf 5704933395) (lf 5704933395)) (node (lf 1121531563521802424) (lf 2007072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 7114276871) (lf 118760409858116) (lf 1155085)) (node (lf 1080969475564863632) (lf 105565330817078) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 9150611998930776129622) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162407) (lf 1130534360165761072) (lf 3162407) (lf 3162407))) (node (node (lf 10537312389) (lf 109964048957512) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 136353133035596) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130507969201946632) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 76974940848136) (lf 3440987) (lf 3440987))) (node (node (lf 10671579287) (lf 11543756840) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125765) (lf 1026937276158738516) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436235950) (lf 1103472078725873686) (lf 131957436235950) (lf 131957436235950)) (node (lf 116558702633044) (lf 118756651761676) (lf 116558702633044) (lf 116558702633044)))) (node (node (node (lf 2483101701) (lf 1032203) (lf 108862791794726) (lf 2483101701)) (node (lf 97318390243469) (lf 126456723505254) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 1035940072937799756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227907) (lf 16443015204) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980775231620) (lf 12886179880) (lf 122060286967896) (lf 7527046286980775231620)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 131948912394330) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244337) (lf 1130511271360757822) (lf 3244337) (lf 3244337))) (node (node (lf 14429708439) (lf 1117002669220626504) (lf 14429708439) (lf 14429708439)) (node (lf 97926090784102505085681668) (lf 15301640282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 1103464381473275916) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359079) (lf 6125057697579801018376) (lf 3359079) (lf 3359079))) (node (node (lf 2886000675) (lf 109964048269352) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 131954281152602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 1103500666028621846) (lf 679987) (lf 679987)) (node (lf 123154362794024) (lf 10066591766) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 13221666949) (lf 954873081225707592) (lf 107763951239216) (lf 13221666949)) (node (lf 7449468971) (lf 1080980470345105492) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 116556688998484) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 1130522264866586662) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 116559776546900) (lf 1187857) (lf 1187857)) (node (lf 12953526455) (lf 1026920777712959542) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1080989262411546724) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 16845930564) (lf 3350935) (lf 3350935))) (node (node (lf 118759605059732) (lf 123155772080218) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412670172896167502018) (lf 15435907174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720617126) (lf 1130512367516958732) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457393) (lf 7969786148149640167432) (lf 3457393) (lf 3457393))) (node (node (lf 2751766533) (lf 963886874261880872) (lf 2751766533) (lf 2751766533)) (node (lf 13758980237) (lf 1117024661869101168) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 134702523695130) (lf 1728691) (lf 1728691)) (node (lf 136350985707640) (lf 8781623039076013375510) (lf 136350985707640) (lf 136350985707640)))) (node (node (node (lf 79791760605864921497911300) (lf 1026937272333533268) (lf 13557497930) (lf 79791760605864921497911300)) (node (lf 62125695639569) (lf 136350985551978) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571222) (lf 9150666041026793046100) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 16443064362) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 1035927980323160118) (lf 1812127763) (lf 1812127763)) (node (lf 105565935550622) (lf 112163608428616) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967029918) (lf 1130485978969063432) (lf 14967029918) (lf 14967029918)) (node (lf 3375437) (lf 1130525566756962392) (lf 3375437) (lf 3375437))) (node (node (lf 86321998758028) (lf 136349911810154) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007083520195) (lf 1035937878343729224) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574827) (lf 1130496974890811412) (lf 69826572574827) (lf 69826572574827)) (node (lf 3416479) (lf 81373255860236) (lf 3416479) (lf 3416479))) (node (node (lf 88859811120682653817520134) (lf 1117015860944044072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079629) (lf 963880279876485192) (lf 16175079629) (lf 16175079629)) (node (lf 16712130791) (lf 138000118136864) (lf 16712130791) (lf 16712130791)) (node (lf 1572871) (lf 12751192096) (lf 1572871) (lf 1572871)))))) (node (node (node (node (node (lf 155653) (lf 13422362635) (lf 999917870841004064) (lf 155653)) (node (lf 127005875364007) (lf 136347495776296) (lf 127005875364007) (lf 127005875364007)) (node (lf 16174882961) (lf 8855446071655795523656) (lf 16174882961) (lf 16174882961)) (node (lf 16577650871) (lf 138001460477984) (lf 16577650871) (lf 16577650871))) (node (node (lf 13490069641) (lf 1117009264881107028) (lf 107764890763326) (lf 13490069641)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348821) (lf 117654858448982) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162395) (lf 1103489672657010736) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 13691486284) (lf 10403111059) (lf 10403111059)) (node (lf 106115624272048) (lf 125357748158536) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321437) (lf 1103472077786349576) (lf 15101321437) (lf 15101321437)) (node (lf 3391829) (lf 16443490398) (lf 3391829) (lf 3391829))) (node (node (lf 1302559) (lf 1409064) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 954875284074168396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574767) (lf 1103489670777962516) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473791) (lf 7305658327697637818380) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597575) (lf 15436177510) (lf 7453277330577507614758) (lf 1597575)) (node (lf 10994736874783047434250) (lf 15436447846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916739) (lf 954875279644983372) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 1130496975964553252) (lf 2007261) (lf 2007261))) (node (node (lf 1207006482449645572) (lf 123154363039840) (lf 111063962566726) (lf 1207006482449645572)) (node (lf 100067571941522) (lf 1080969475899916342) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930391) (lf 1080981566769725526) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326247) (lf 134703463465030) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 125357211746404) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 14227947604) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1103492968507588616) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375457) (lf 6051207670890045292552) (lf 3375457) (lf 3375457))) (node (node (lf 14966841503) (lf 13690830888) (lf 14966841503) (lf 14966841503)) (node (lf 14564270277) (lf 117660629811286) (lf 14564270277) (lf 14564270277)) (node (lf 24696987696) (lf 1103478675795738646) (lf 24696987696) (lf 24696987696)) (node (lf 136349911933048) (lf 12349243412) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 2483200005) (lf 112163071557639) (lf 122056931524646) (lf 2483200005)) (node (lf 1062946280693907620) (lf 963880282963492936) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 963886874530332756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3318163) (lf 1130500274633703462) (lf 3318163) (lf 3318163))) (node (node (lf 81605370723245044590002182) (lf 10469720104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802505339063) (lf 8412679167994082541622) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 1026943868799320160) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473717) (lf 1130525565012131902) (lf 3473717) (lf 3473717))) (node (node (lf 12416376981) (lf 963886878959517780) (lf 12416376981) (lf 12416376981)) (node (lf 125907840311491) (lf 1032282) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1103472078054785036) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 8781388844198808289288) (lf 3359083) (lf 3359083))) (node (node (lf 11476967587) (lf 123158187999272) (lf 11476967587) (lf 11476967587)) (node (lf 13691871370) (lf 1080987068757049440) (lf 13691871370) (lf 13691871370)) (node (lf 2007251) (lf 16845553686) (lf 2007251) (lf 2007251)) (node (lf 131950724382760) (lf 999900282413105174) (lf 131950724382760) (lf 131950724382760)))) (node (node (node (lf 188423) (lf 1117002667811340360) (lf 7969903263730184568880) (lf 188423)) (node (lf 11879702695) (lf 117659287928918) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 1008922873220038740) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293453) (lf 1130534359494672422) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 11544002666) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 13691781196) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 126452293779558) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 1103503967784779846) (lf 3211591) (lf 3211591))) (node (node (lf 10404368998033136959498) (lf 10470015066) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412670172896167501956) (lf 16643981418) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 1130534357749841932) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506547) (lf 12349145096) (lf 3506547) (lf 3506547))) (node (node (lf 125355869642914) (lf 1117009263874179112) (lf 125355869642914) (lf 125355869642914)) (node (lf 14832738445) (lf 8265096218100487585864) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 1130514567479771162) (lf 2023543) (lf 2023543)) (node (lf 900819990092513334) (lf 7305793443383040573466) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 286731) (lf 14228217940) (lf 7969741127546529169444) (lf 286731)) (node (lf 1035927981531652230) (lf 12215222326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955087179920) (lf 1035937872572366920) (lf 131955087179920) (lf 131955087179920)) (node (lf 25233924214) (lf 138001997414432) (lf 25233924214) (lf 25233924214))) (node (node (lf 221195) (lf 1035945571099918422) (lf 122058542137406) (lf 221195)) (node (lf 132504104607917) (lf 126456051843126) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 8412724221582542372950) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 1103492971191943216) (lf 3293467) (lf 3293467))) (node (node (lf 1220629) (lf 15033663584) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 13422805064) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 1103475376321282056) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 16846274670) (lf 3359063) (lf 3359063))) (node (node (lf 6375612447) (lf 117659287601192) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 1026932878112227404) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 1103503964429336596) (lf 69826438291535) (lf 69826438291535)) (node (lf 116557292929035) (lf 882806691430170636) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1335443) (lf 1138794) (lf 999900283486847014) (lf 1335443)) (node (lf 95669055742090) (lf 1409150) (lf 95669055742090) (lf 95669055742090)) (node (lf 1744981) (lf 963882478899740748) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640414) (lf 1103486373316771876) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112710479093893) (lf 1080990363735162982) (lf 8781623065464292442182) (lf 112710479093893)) (node (lf 169328146415636) (lf 8265042165009354391606) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711885015) (lf 123152416637018) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 134704671424600) (lf 3195179) (lf 3195179))) (node (node (lf 10256777044238822162438) (lf 136352328024184) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 55530236715075) (lf 14362034262) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542244) (lf 1103503963624030216) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 7969687068957837836296) (lf 3514795) (lf 3514795))) (node (node (lf 158336117121054) (lf 15033172008) (lf 158336117121054) (lf 158336117121054)) (node (lf 972888033719779464) (lf 1080981571198910550) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177905) (lf 1103486372377247766) (lf 16175177905) (lf 16175177905)) (node (lf 11543052299) (lf 7969885233938512265236) (lf 11543052299) (lf 11543052299)))) (node (node (node (lf 10000343173) (lf 123158188318816) (lf 108863060230186) (lf 10000343173)) (node (lf 1433647) (lf 954875282731991116) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 8855401042256591503444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 1103489671985922086) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 136349911810088) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 1026920777310224438) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 123153758896224) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 1103490773510832196) (lf 3408183) (lf 3408183))) (node (node (lf 14564139159) (lf 1080980469271363668) (lf 14564139159) (lf 14564139159)) (node (lf 125908377215173) (lf 131956428636256) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 1130496974353940492) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244399) (lf 7969741112153366380552) (lf 3244399) (lf 3244399))) (node (node (lf 12013854883) (lf 954873077803057192) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 125357211500644) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 137999044313114) (lf 2023635) (lf 2023635)) (node (lf 1409035) (lf 107762206408726) (lf 1409035) (lf 1409035)))) (node (node (node (lf 1237127) (lf 112157300195339) (lf 12752191550) (lf 1237127)) (node (lf 12819226795) (lf 1117015864433901664) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 1026937271729553492) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260687) (lf 1130507971483648042) (lf 3260687) (lf 3260687))) (node (node (lf 1187981) (lf 900819991501799478) (lf 1187981) (lf 1187981)) (node (lf 1432213954964602910) (lf 15033958496) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 105785658228184424664121374) (lf 136347898544234) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342663) (lf 1130534361642156102) (lf 3342663) (lf 3342663))) (node (node (lf 711654513434574986) (lf 1117015863360159840) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687899719) (lf 16644030584) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177933) (lf 134700106776596) (lf 16175177933) (lf 16175177933)) (node (lf 3424633) (lf 108860778528776) (lf 3424633) (lf 3424633))) (node (node (lf 1368103) (lf 123151745499176) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 9150539933640156676168) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 16845586458) (lf 8121147447) (lf 8121147447)) (node (lf 1026920779659116598) (lf 11006148640) (lf 1026920779659116598) (lf 1026920779659116598))))) (node (node (node (node (lf 77978150488493595035746308) (lf 737291) (lf 882806693040783396) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 1573036) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1117002666804592712) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437720) (lf 138003205521440) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1269899) (lf 117656804900950) (lf 7969903274725300846660) (lf 1269899)) (node (lf 1080969475564880044) (lf 12214845494) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865737) (lf 9150593984532266614870) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 1130525564072607792) (lf 3277089) (lf 3277089))) (node (node (lf 10537312403) (lf 16107405424) (lf 10537312403) (lf 10537312403)) (node (lf 5570617411) (lf 123158993305676) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3342681) (lf 7231754255613330292744) (lf 3342681) (lf 3342681))) (node (node (lf 4228112407) (lf 126455380754472) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061188665412) (lf 963886881375436884) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16108085478) (lf 1130488178931875862) (lf 16108085478) (lf 16108085478)) (node (lf 1277963) (lf 7969885229540465754124) (lf 1277963) (lf 1277963)))) (node (node (node (lf 1089541) (lf 16643981323) (lf 8191237165519779430438) (lf 1089541)) (node (lf 97318390292621) (lf 12886311002) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 9150593979034708475980) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 1130514568150859812) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 136348502573176) (lf 118760812511306) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 918834386655871030) (lf 65425170161703) (lf 65425170161703)) (node (lf 136903762026697) (lf 126450951569498) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326251) (lf 2007224) (lf 3326251) (lf 3326251))) (node (node (lf 12282159251) (lf 1008916278163537992) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 131955757547606) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1103512759717183496) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 909801896485847048) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 16107044904) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 125357211287642) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1103490770423824406) (lf 974899) (lf 974899)) (node (lf 109960223064104) (lf 118757188632596) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 11074117765) (lf 12886007934) (lf 972878686393663536) (lf 11074117765)) (node (lf 7449485359) (lf 1008922876307046484) (lf 7449485359) (lf 7449485359)) (node (lf 48934106587159) (lf 116555346821204) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 1103492970520854566) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 12886311068) (lf 1433735) (lf 1433735)) (node (lf 9076626847213796245654) (lf 1008906379203444790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1035953265735155812) (lf 14832804045) (lf 14832804045)) (node (lf 3244351) (lf 1130522266879852612) (lf 3244351) (lf 3244351))) (node (node (lf 14564139145) (lf 1026938373254447190) (lf 14564139145) (lf 14564139145)) (node (lf 117111747289221) (lf 131956697071716) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 1130507969470382092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375473) (lf 93467615510536) (lf 3375473) (lf 3375473))) (node (node (lf 8338730055520019054755) (lf 112157300195368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 182524098150412) (lf 131954281152618) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056371) (lf 1130496975293464602) (lf 2056371) (lf 2056371)) (node (lf 11543863402) (lf 111060741341206) (lf 11543863402) (lf 11543863402)))) (node (node (node (lf 40134925950981) (lf 963886877818667092) (lf 13289062470) (lf 40134925950981)) (node (lf 16040583343) (lf 126455380787302) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 1080980466318524500) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195157) (lf 1103500667370799146) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 100066027847734) (lf 1204243) (lf 1204243)) (node (lf 106115691372703) (lf 16107700336) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269340830) (lf 1103463281693196296) (lf 123160269340830) (lf 123160269340830)) (node (lf 3244363) (lf 16443326538) (lf 3244363) (lf 3244363))) (node (node (lf 86322065875085) (lf 1080990364876013670) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 109964048416840) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906480301) (lf 1103473178103300116) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 118756383326216) (lf 3539321) (lf 3539321))) (node (node (lf 30239724199971) (lf 136347495645224) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449862223) (lf 963880278534307912) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 134701314785312) (lf 7986798679) (lf 7986798679)) (node (lf 1116992772206690358) (lf 882802288551657504) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 111061680865316) (lf 1335429)) (node (lf 1400875) (lf 14362706006) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 7896161338824648720460) (lf 6107619411) (lf 6107619411)) (node (lf 136905573990584) (lf 2056224) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1206973497100812292) (lf 9329000538) (lf 122058944790596) (lf 1206973497100812292)) (node (lf 1466419) (lf 1008911881861857334) (lf 1466419) (lf 1466419)) (node (lf 119311441764553) (lf 1026938371241181270) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 134702926594110) (lf 3211559) (lf 3211559))) (node (node (lf 14295474325) (lf 112163072213068) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 13691240524) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1103489669972656136) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 7231790284410349322248) (lf 3473755) (lf 3473755))) (node (node (lf 12819095707) (lf 100061598367784) (lf 12819095707) (lf 12819095707)) (node (lf 110514274869385) (lf 1035944475413495892) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040902830) (lf 1130493676490096662) (lf 16040902830) (lf 16040902830)) (node (lf 117658214260822) (lf 122055186694156) (lf 117658214260822) (lf 117658214260822)))) (node (node (node (lf 4630585349) (lf 1138814) (lf 7969903258232626429990) (lf 4630585349)) (node (lf 130304007577765) (lf 131954281644144) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522401300) (lf 1117004865827848268) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 16845668388) (lf 3252619) (lf 3252619))) (node (node (lf 253969) (lf 109961632350248) (lf 8781650096957661364312) (lf 253969)) (node (lf 101717107957927) (lf 8412670160794827784246) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 8456585306) (lf 15101272265) (lf 15101272265)) (node (lf 3260721) (lf 1130512370872401982) (lf 3260721) (lf 3260721))) (node (node (lf 14429905047) (lf 109961632792648) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 15435874394) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1130485979237498892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408231) (lf 7305649318299359805448) (lf 3408231) (lf 3408231))) (node (node (lf 3422871587) (lf 112163071557672) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 12885934170) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1666396739890462770) (lf 1130522263792844822) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125353386082344) (lf 7305658333195195957270) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 13221798021) (lf 963880280480464968) (lf 8781532981377116962864) (lf 13221798021)) (node (lf 4228243495) (lf 1117009267364134996) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 8412724220483030745172) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 1103503965637296166) (lf 3178765) (lf 3178765))) (node (node (lf 1140957193) (lf 11544002650) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 1035927978309894198) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 125352782151780) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 1130534361507938372) (lf 3547567) (lf 3547567))) (node (node (lf 118759605059720) (lf 126454307012698) (lf 118759605059720) (lf 118759605059720)) (node (lf 7822338331541218279556) (lf 131956831289446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870067985174806694) (lf 1130514566540247052) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 96766150443016) (lf 3482023) (lf 3482023))) (node (node (lf 6778331173) (lf 1008922871206674472) (lf 6778331173) (lf 6778331173)) (node (lf 112713566560397) (lf 131954281267312) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 138001058578458) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 11543863422) (lf 122055857782806) (lf 11543863422) (lf 11543863422)))) (node (node (node (lf 9740205152082650513412) (lf 1035944471588290644) (lf 999917876880851032) (lf 9740205152082650513412)) (node (lf 1369121227842846736) (lf 136350985601144) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076770979996205891734) (lf 1080980467258097748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 16845717546) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 100066027978806) (lf 10134659219) (lf 10134659219)) (node (lf 105565935485086) (lf 116561655005256) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 1103466580228128776) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 16443441240) (lf 3391821) (lf 3391821))) (node (node (lf 120956816408724) (lf 10470015082) (lf 120956816408724) (lf 120956816408724)) (node (lf 127008023060679) (lf 109964048547912) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 1130500273425743892) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359103) (lf 882782497342226444) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120685952419553286) (lf 126450951569448) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101173905) (lf 1035937872303833160) (lf 15101173905) (lf 15101173905)) (node (lf 16712130775) (lf 138000520839200) (lf 16712130775) (lf 16712130775)) (node (lf 1572999) (lf 13153894432) (lf 1572999) (lf 1572999)))))) (node (node (node (node (node (lf 286725) (lf 13690830859) (lf 14496235552) (lf 286725)) (node (lf 819750800901554310) (lf 8456585256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16175079569) (lf 9150593976835685220424) (lf 16175079569) (lf 16175079569)) (node (lf 1117028512710705334) (lf 134703328296992) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 900799099506311300) (lf 117656804606038) (lf 108864402407486) (lf 900799099506311300)) (node (lf 132503030849709) (lf 12214550582) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106603593) (lf 1080981565830021206) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 1130511270421233712) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 14228357204) (lf 14161207443) (lf 14161207443)) (node (lf 12953567416) (lf 13422641224) (lf 12953567416) (lf 12953567416)) (node (lf 15101321433) (lf 1130493675550572552) (lf 15101321433) (lf 15101321433)) (node (lf 3424597) (lf 16846143582) (lf 3424597) (lf 3424597))) (node (node (lf 2214846491) (lf 109962706092072) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575462789254) (lf 963882483328925772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438324327) (lf 1103490770289606676) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506559) (lf 91268860657676) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1204363) (lf 868359) (lf 7969786164642314584102) (lf 1204363)) (node (lf 96218878664867) (lf 1409130) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916691) (lf 8265105227498765598796) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 1130500274499485732) (lf 1941725) (lf 1941725))) (node (node (lf 95118293082253) (lf 1080989263955099748) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 417829) (lf 105565331111990) (lf 417829) (lf 417829)) (node (lf 15101272279) (lf 1117010363788755030) (lf 15101272279) (lf 15101272279)) (node (lf 3408169) (lf 138001998348358) (lf 3408169) (lf 3408169))) (node (node (lf 10256632915856606773254) (lf 126456723374182) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8338874188302428700867) (lf 131955623329876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1130514566271811592) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 7305586267904576503816) (lf 3408225) (lf 3408225))) (node (node (lf 999903581552459926) (lf 14227767336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495625) (lf 1008923977160851542) (lf 13490495625) (lf 13490495625)) (node (lf 16175194349) (lf 1130500273559961622) (lf 16175194349) (lf 16175194349)) (node (lf 136349911965816) (lf 7305793440084505690132) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 4630683653) (lf 112163071557643) (lf 130853024677926) (lf 4630683653)) (node (lf 1062946280693907596) (lf 1008916279237279816) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 8265105231896812109908) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 134702523793446) (lf 3350935) (lf 3350935))) (node (node (lf 1187979) (lf 123155772080168) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 9150548930943806783542) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 8855473106447699329120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 16443228222) (lf 3506485) (lf 3506485))) (node (node (lf 14563860629) (lf 1026937273742819412) (lf 14563860629) (lf 14563860629)) (node (lf 125908377182403) (lf 125359358771296) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1130493675819008012) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391851) (lf 7231871349203642138632) (lf 3391851) (lf 3391851))) (node (node (lf 12013838499) (lf 12885770280) (lf 12013838499) (lf 12013838499)) (node (lf 112163810721930) (lf 1117015865776078944) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 1103512760656707606) (lf 2007219) (lf 2007219)) (node (lf 136348502523944) (lf 12349259798) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 319495) (lf 109960223506504) (lf 8191327243009885143088) (lf 319495)) (node (lf 12819243183) (lf 11543593050) (lf 12819243183) (lf 12819243183)) (node (lf 103367511405016791359471638) (lf 1026937270387376212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 1130500274902138922) (lf 3162383) (lf 3162383))) (node (node (lf 3288604689) (lf 136350985846904) (lf 3288604689) (lf 3288604689)) (node (lf 69823216672815) (lf 14228652116) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701855) (lf 9150666050922397696102) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 1130525565549002822) (lf 3227975) (lf 3227975))) (node (node (lf 1270064574955216906) (lf 1026943870812586080) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1630279) (lf 1032298) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 1130485979774369812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 125355399856260) (lf 117653784674344) (lf 125355399856260) (lf 125355399856260)) (node (lf 15906480269) (lf 8412670170690432434248) (lf 15906480269) (lf 15906480269)) (node (lf 8523817079) (lf 1103500666297057306) (lf 8523817079) (lf 8523817079)) (node (lf 954863185621057590) (lf 8191327230915257237530) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 91270471270436) (lf 286739)) (node (lf 26940786663461) (lf 963870387358842934) (lf 26940786663461) (lf 26940786663461)) (node (lf 131956429389968) (lf 8855473093253559795784) (lf 131956429389968) (lf 131956429389968)) (node (lf 206716307161176) (lf 134703730999328) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 352267) (lf 1035945568885194763) (lf 130854635290686) (lf 352267)) (node (lf 132503030833297) (lf 12214681654) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 8486511197877514797142) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 1130514568956166192) (lf 3178785) (lf 3178785))) (node (node (lf 5704425491) (lf 15302099044) (lf 5704425491) (lf 5704425491)) (node (lf 4765294659) (lf 116561923440716) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130496974085505032) (lf 6913040483) (lf 6913040483)) (node (lf 3424599) (lf 630578716770140168) (lf 3424599) (lf 3424599))) (node (node (lf 2080595991) (lf 11543461928) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1035940077366984780) (lf 40136939708425) (lf 40136939708425)) (node (lf 110620845065368920025317422) (lf 16442884116) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 100066028216374) (lf 12349177868) (lf 100066028216374) (lf 100066028216374)))) (node (node (node (lf 1597587) (lf 16107044871) (lf 12349390886) (lf 1597587)) (node (lf 94569476931722) (lf 112163072344140) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972369477) (lf 112157300310092) (lf 48933972369477) (lf 48933972369477)) (node (lf 1720444884563640382) (lf 1130507971080994852) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112711552835717) (lf 126452897923174) (lf 122059079008326) (lf 112711552835717)) (node (lf 1499191) (lf 8486403093894271664182) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 1080987063388209242) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244331) (lf 138003206307928) (lf 3244331) (lf 3244331))) (node (node (lf 10256777044239291965446) (lf 12886179966) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55530505150531) (lf 123159664394326) (lf 55530505150531) (lf 55530505150531)) (node (lf 1603336999258325028) (lf 1130525561388253192) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 747672307484590088) (lf 3375461) (lf 3375461))) (node (node (lf 1297089471455674384) (lf 15301640232) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1663051) (lf 1117010368217940054) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 1130507970141470742) (lf 132507124990128) (lf 132507124990128)) (node (lf 327687) (lf 108861583835156) (lf 327687) (lf 327687)))) (node (node (node (lf 11074084997) (lf 126456723202150) (lf 7969903260431649685546) (lf 11074084997)) (node (lf 3288719403) (lf 1035940076024807500) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 9150548947436481200212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 1130511269750145062) (lf 3547567) (lf 3547567))) (node (node (lf 1302667) (lf 10470015016) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 100062672404534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 9150666047623862812768) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 1130512371275055172) (lf 3424567) (lf 3424567))) (node (node (lf 12416360585) (lf 116558702559316) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853765) (lf 136354475212896) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 1103478675124649996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3285391) (lf 91268592222216) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 1026930672914726952) (lf 15235080355) (lf 15235080355)) (node (lf 182524098199620) (lf 126456722964582) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023603) (lf 1130493676758532122) (lf 2023603) (lf 2023603)) (node (lf 1409163) (lf 7969885235038023893014) (lf 1409163) (lf 1409163)))) (node (node (node (lf 1368199) (lf 1117004867103031372) (lf 999906881764573252) (lf 1368199)) (node (lf 16040452267) (lf 123156846067808) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 1035944469642133588) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293455) (lf 1130511270018580522) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 918834390011314230) (lf 11879456905) (lf 11879456905)) (node (lf 11732696719070564040734) (lf 15302393956) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105785658223678075989245982) (lf 1117024657439916144) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457353) (lf 1103500669518282826) (lf 3457353) (lf 3457353))) (node (node (lf 86871888846986) (lf 123155772325984) (lf 86871888846986) (lf 86871888846986)) (node (lf 98530627489893313900199942) (lf 918844288031883336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177901) (lf 137998641659924) (lf 16175177901) (lf 16175177901)) (node (lf 3449251) (lf 7969903241739952013320) (lf 3449251) (lf 3449251))) (node (node (lf 30239321546787) (lf 125351037190184) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 954873080621727816) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 1130534358689366042) (lf 8523800679) (lf 8523800679)) (node (lf 1035927978913873974) (lf 11140382752) (lf 1035927978913873974) (lf 1035927978913873974))))) (node (node (node (node (lf 1106053) (lf 1138778) (lf 972878685588357156) (lf 1106053)) (node (lf 1333091880732508196) (lf 13423181896) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 109959619362888) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 134705073340448) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400971) (lf 126452897726554) (lf 111063828348996) (lf 1400971)) (node (lf 1080961229026328720) (lf 918839889314283574) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526963769417) (lf 1026938369899003990) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293473) (lf 16443113520) (lf 3293473) (lf 3293473))) (node (node (lf 14295408787) (lf 16644276344) (lf 14295408787) (lf 14295408787)) (node (lf 13356277955) (lf 13691076684) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 138001058430984) (lf 6913024067) (lf 6913024067)) (node (lf 3359067) (lf 7453115184498247565320) (lf 3359067) (lf 3359067))) (node (node (lf 6375596055) (lf 11543593000) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061188648968) (lf 116561118183508) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131957436235950) (lf 134700240994326) (lf 131957436235950) (lf 131957436235950)) (node (lf 1278091) (lf 108861046964236) (lf 1278091) (lf 1278091)))) (node (node (node (lf 872488965) (lf 16644137080) (lf 107763280150566) (lf 872488965)) (node (lf 95119232770189) (lf 123158188621920) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 9150611993433217990732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1103500666968145956) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 11544002600) (lf 122059347443786) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 8855355989767643299894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 1080990361923141722) (lf 14564368585) (lf 14564368585)) (node (lf 3178801) (lf 2056376) (lf 3178801) (lf 3178801))) (node (node (lf 14429642899) (lf 1035937875927810120) (lf 14429642899) (lf 14429642899)) (node (lf 55531042086981) (lf 136353804124246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260036) (lf 1130534357481406472) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506533) (lf 999873890375434248) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 16643981352) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 126456722931802) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 1130512368188047382) (lf 811091) (lf 811091)) (node (lf 116557292929064) (lf 122055723565076) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 13221601413) (lf 12885934091) (lf 12349472816) (lf 13221601413)) (node (lf 3154468903) (lf 1026937274816561236) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 1080980466318393428) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 1130514568285077542) (lf 3260681) (lf 3260681))) (node (node (lf 1433759) (lf 109962706780232) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651826838) (lf 9150593966940080570422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 8855473108646722584676) (lf 14832803997) (lf 14832803997)) (node (lf 3277119) (lf 1130525565414785092) (lf 3277119) (lf 3277119))) (node (node (lf 101165137297544) (lf 1117010365802020950) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1130511268005314572) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408241) (lf 7305703361494888349704) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 1080976068271767592) (lf 1351717) (lf 1351717)) (node (lf 13758980293) (lf 136352327729258) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 1103478676064174106) (lf 1859795) (lf 1859795)) (node (lf 131952939163760) (lf 8191327228716233981974) (lf 131952939163760) (lf 131952939163760)))) (node (node (node (lf 9740061023700435124228) (lf 1008922873824018516) (lf 972888582535184458) (lf 9740061023700435124228)) (node (lf 1450033) (lf 1080990365949755494) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1117009263874359380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 1130522265135022122) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 1008906382558887990) (lf 1543675923) (lf 1543675923)) (node (lf 864796144030826654) (lf 16644571256) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15034212510) (lf 1130484879457419272) (lf 15034212510) (lf 15034212510)) (node (lf 3260747) (lf 16845979722) (lf 3260747) (lf 3260747))) (node (node (lf 121506572230797) (lf 126454307209318) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 1008916280579457096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1130494775867523092) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 122054918258696) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 123152416636968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101173961) (lf 8855401035659521736776) (lf 15101173961) (lf 15101173961)) (node (lf 7986798647) (lf 137999849668640) (lf 7986798647) (lf 7986798647)) (node (lf 100064014286855) (lf 11811553312) (lf 100064014286855) (lf 100064014286855))))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 8191327236412815376420) (lf 1597573)) (node (lf 1342097980609806346) (lf 1409114) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 6107586627) (lf 8265096220299510841420) (lf 6107586627) (lf 6107586627)) (node (lf 2056429) (lf 134706147213344) (lf 2056429) (lf 2056429))) (node (node (lf 9887797105876965343236) (lf 9060728922) (lf 130855037943876) (lf 9887797105876965343236)) (node (lf 450611) (lf 1026926280371372086) (lf 450611) (lf 450611)) (node (lf 136903762043093) (lf 1035945570495938646) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 138001461477438) (lf 3227943) (lf 3227943))) (node (node (lf 14295408773) (lf 117660630351958) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 117661971955796) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 1130511267736879112) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 7305577260705321746440) (lf 3490139) (lf 3490139))) (node (node (lf 14966579355) (lf 100064014286888) (lf 14966579355) (lf 14966579355)) (node (lf 14564270279) (lf 1080980471687282772) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 1103473178237517846) (lf 1974385) (lf 1974385)) (node (lf 123155772399712) (lf 7010438369321756573716) (lf 123155772399712) (lf 123155772399712)))) (node (node (node (lf 1409392645) (lf 109964048269319) (lf 111061815083046) (lf 1409392645)) (node (lf 130304007577741) (lf 12886311038) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530437) (lf 112158642618444) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 1130534359360454692) (lf 3260675) (lf 3260675))) (node (node (lf 385041) (lf 112160655638568) (lf 130856380121176) (lf 385041)) (node (lf 101717107957911) (lf 954863183674900534) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 131949851967578) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 1130514569895690302) (lf 3309873) (lf 3309873))) (node (node (lf 118209782145171) (lf 1035940074951065676) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681115941660810297348) (lf 868442) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 1130488178260787212) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424615) (lf 7453223270889304653832) (lf 3424615) (lf 3424615))) (node (node (lf 6644097059) (lf 116561118134312) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 1026943873228505184) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023669) (lf 1103503964563554326) (lf 2023669) (lf 2023669)) (node (lf 126452897726504) (lf 7969741119849947774998) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 7231862348606289805445) (lf 1008916276754251848) (lf 7969885249331675054128) (lf 7231862348606289805445)) (node (lf 7449468967) (lf 116559776301140) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 1008922871877861460) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195149) (lf 1130525563401519142) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 123156846313568) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 100064014712886) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 1080989263351119972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 1130514570432561222) (lf 3178821) (lf 3178821))) (node (node (lf 118759605043336) (lf 10469851226) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412634141899923931268) (lf 136354877866086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 1103500665357533196) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359091) (lf 882806691161735176) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565667) (lf 1026937269984591912) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738501) (lf 918844282260521032) (lf 14832738501) (lf 14832738501)) (node (lf 2040053) (lf 1130507970409906202) (lf 2040053) (lf 2040053)) (node (lf 12214255623) (lf 8781650060673777647638) (lf 12214255623) (lf 12214255623)))) (node (node (node (lf 9740205152083120300038) (lf 116555346771979) (lf 14497022040) (lf 9740205152083120300038)) (node (lf 11216124826914795094032) (lf 12886392886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798002144061472918) (lf 1117009264277127252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277079) (lf 1130534359763107882) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 100066028142646) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 117661166649416) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018337) (lf 1130488177992351752) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457357) (lf 16846094424) (lf 3457357) (lf 3457357))) (node (node (lf 120956816408716) (lf 131951865348208) (lf 120956816408716) (lf 120956816408716)) (node (lf 127008023044291) (lf 1080973874617516104) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 134702523645972) (lf 62129856929839) (lf 62129856929839)) (node (lf 3383707) (lf 891789696731185164) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 1080990361923141672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174915729) (lf 109958277054536) (lf 16174915729) (lf 16174915729)) (node (lf 16712130743) (lf 16443179040) (lf 16712130743) (lf 16712130743)) (node (lf 1572875) (lf 1071964470836232224) (lf 1572875) (lf 1572875)))))) (node (node (node (node (node (lf 548869) (lf 13691347020) (lf 1071975465952673824) (lf 548869)) (node (lf 1035923583015338118) (lf 1117024657037197352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131956429390024) (lf 1008916276150272072) (lf 131956429390024) (lf 131956429390024)) (node (lf 2039929) (lf 138001863180320) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 1008923973335646294) (lf 118760007204926) (lf 1138699)) (node (lf 132504104607919) (lf 123157516910646) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882133) (lf 1117010363385856086) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244315) (lf 1103490772168654896) (lf 3244315) (lf 3244315))) (node (node (lf 14161240211) (lf 14362574934) (lf 14161240211) (lf 14161240211)) (node (lf 12953567408) (lf 131954818023496) (lf 12953567408) (lf 12953567408)) (node (lf 15101305049) (lf 1103473177297993736) (lf 15101305049) (lf 15101305049)) (node (lf 3473749) (lf 1130534363252768862) (lf 3473749) (lf 3473749))) (node (node (lf 2214846487) (lf 112161729380392) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575395639430) (lf 112163071672396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 61030076833871) (lf 1130514567077117972) (lf 61030076833871) (lf 61030076833871)) (node (lf 10470088715) (lf 7231916387398939181068) (lf 10470088715) (lf 10470088715)))) (node (node (node (lf 1335435) (lf 1106026) (lf 96768163708966) (lf 1335435)) (node (lf 783720904639398026) (lf 16107536496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 8412679180088710447180) (lf 14430134467) (lf 14430134467)) (node (lf 137455329968348) (lf 134702523777060) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 112711552868493) (lf 1117018060974129252) (lf 8191327255104513048646) (lf 112711552868493)) (node (lf 417813) (lf 7527172402059630149686) (lf 417813) (lf 417813)) (node (lf 136903762043081) (lf 1026943867054456922) (lf 136903762043081) (lf 136903762043081)) (node (lf 3457321) (lf 134703731900490) (lf 3457321) (lf 3457321))) (node (node (lf 10256777031044682629126) (lf 12886179946) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 136353669906516) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 1103500665089097736) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440993) (lf 8191029983444245594120) (lf 3440993) (lf 3440993))) (node (node (lf 158331889238032) (lf 14362001448) (lf 158331889238032) (lf 158331889238032)) (node (lf 119310502109321) (lf 1026938375670366294) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 134702523662358) (lf 132507192107185) (lf 132507192107185)) (node (lf 11543052295) (lf 7969876226739257507860) (lf 11543052295) (lf 11543052295)))) (node (node (node (lf 4630814725) (lf 117660630179926) (lf 12349423658) (lf 4630814725)) (node (lf 1062944631225090188) (lf 109962706370632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 8412679184486756958292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 138001058676774) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 10469851176) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 963870384271835190) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 1035951068054077536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 16845881406) (lf 3522869) (lf 3522869))) (node (node (lf 12416376969) (lf 1035944472997576788) (lf 12416376969) (lf 12416376969)) (node (lf 117111747322053) (lf 126458870415456) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 1103473177566429196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 7305658325498614562824) (lf 3441003) (lf 3441003))) (node (node (lf 15235063971) (lf 131954281152552) (lf 15235063971) (lf 15235063971)) (node (lf 13624688778) (lf 123158188245088) (lf 13624688778) (lf 13624688778)) (node (lf 2056439) (lf 1130534358420930582) (lf 2056439) (lf 2056439)) (node (lf 9060728872) (lf 7231979443291280621590) (lf 9060728872) (lf 9060728872)))) (node (node (node (lf 581639) (lf 954875280248963148) (lf 118759067680816) (lf 581639)) (node (lf 16040468655) (lf 11543756890) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 8855464092651374805076) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 134702523826218) (lf 3211535) (lf 3211535))) (node (node (lf 9731940489) (lf 11544002686) (lf 9731940489) (lf 9731940489)) (node (lf 69823216672799) (lf 14362869846) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451415) (lf 1117019159881777254) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 16443293766) (lf 3260743) (lf 3260743))) (node (node (lf 10404368998033136959498) (lf 1035951070067343456) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 47833655337027) (lf 136355548954736) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630361895557480490) (lf 1103466581033435156) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3375481) (lf 107761266884616) (lf 3375481) (lf 3375481))) (node (node (lf 1026915284114751620) (lf 1008923970718318632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 954873079279550536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147495) (lf 1130525562596212762) (lf 8121147495) (lf 8121147495)) (node (lf 963870384875814966) (lf 118757591285786) (lf 963870384875814966) (lf 963870384875814966))))) (node (node (node (node (lf 548883) (lf 14362001419) (lf 7969786163542802956324) (lf 548883)) (node (lf 22542605918217) (lf 1026920782142144566) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429357200) (lf 1035937873914544200) (lf 131956429357200) (lf 131956429357200)) (node (lf 25233924184) (lf 138002265882656) (lf 25233924184) (lf 25233924184))) (node (node (lf 614411) (lf 1080981567373705302) (lf 108864805060676) (lf 614411)) (node (lf 132504104607889) (lf 131953610063926) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332425) (lf 1008923971389489238) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 1103500667773452336) (lf 3211553) (lf 3211553))) (node (node (lf 5704425477) (lf 15436316774) (lf 5704425477) (lf 5704425477)) (node (lf 5033730115) (lf 117661435084876) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103478674856214536) (lf 7181475939) (lf 7181475939)) (node (lf 3178841) (lf 6124949611188743929864) (lf 3178841) (lf 3178841))) (node (node (lf 4228112411) (lf 123156845821992) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1080976073640771660) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361578709332567638062) (lf 16845537300) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 1277959) (lf 7305793435686459179020) (lf 1277959) (lf 1277959)))) (node (node (node (lf 1597603) (lf 16107266160) (lf 1071957877524906022) (lf 1597603)) (node (lf 95668988559498) (lf 116561118855252) (lf 95668988559498) (lf 95668988559498)) (node (lf 48933972369429) (lf 8412724216084984234060) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563509310) (lf 1103489671851704356) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112711552966797) (lf 126452293746699) (lf 8781650087062056714310) (lf 112711552966797)) (node (lf 34638307680295) (lf 900819988146356278) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1035953265466703962) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260715) (lf 134705074077790) (lf 3260715) (lf 3260715))) (node (node (lf 84023517546408279781031942) (lf 954873082634993736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734412161093) (lf 126458199326806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 16442785800) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 882780298318970888) (lf 3391845) (lf 3391845))) (node (node (lf 1297089471455674384) (lf 15435874344) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 50033081294923) (lf 117660630106198) (lf 50033081294923) (lf 50033081294923)) (node (lf 974947) (lf 1103489670912180246) (lf 974947) (lf 974947)) (node (lf 1105960) (lf 8781541973183208931348) (lf 1105960) (lf 1105960)))) (node (node (node (lf 13221568645) (lf 12885770247) (lf 8781623050071129653290) (lf 13221568645)) (node (lf 3288719399) (lf 1080976072298594380) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 963886876946251860) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 1103490771497566246) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 100067102130230) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925158) (lf 100064014581814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 1080987064327864416) (lf 15101305037) (lf 15101305037)) (node (lf 3522871) (lf 1130514570298343492) (lf 3522871) (lf 3522871))) (node (node (lf 14563844233) (lf 117658213892182) (lf 14563844233) (lf 14563844233)) (node (lf 125907571875973) (lf 15033417824) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 1130500272888872972) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309935) (lf 6494019600652427411464) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 182524098199564) (lf 1080990367291932774) (lf 182524098199564) (lf 182524098199564)) (node (lf 2056419) (lf 1103473178505953306) (lf 2056419) (lf 2056419)) (node (lf 11543461895) (lf 108861718052886) (lf 11543461895) (lf 11543461895)))) (node (node (node (lf 1630343) (lf 963886877550231636) (lf 13154844740) (lf 1630343)) (node (lf 12819226791) (lf 1117018063457157220) (lf 12819226791) (lf 12819226791)) (node (lf 119311441649815) (lf 8855473099850629562452) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 1130512369530224682) (lf 3326223) (lf 3326223))) (node (node (lf 1187977) (lf 954863187030343734) (lf 1187977) (lf 1187977)) (node (lf 11732696719070564040734) (lf 15436611686) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162911) (lf 1103458883646619656) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162443) (lf 1130522267282505802) (lf 3162443) (lf 3162443))) (node (node (lf 85772310036618) (lf 1117018062383415396) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217785703672605851654) (lf 954873085050912840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676941) (lf 1103472078591655956) (lf 15906676941) (lf 15906676941)) (node (lf 3473785) (lf 111059801817096) (lf 3473785) (lf 3473785))) (node (node (lf 30239724216359) (lf 7114276904) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989319) (lf 8265105225299742343240) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 134701180551200) (lf 8523800663) (lf 8523800663)) (node (lf 100064887128118) (lf 882798990016725024) (lf 100064887128118) (lf 100064887128118))))) (node (node (node (node (lf 1138821) (lf 15033491552) (lf 12349374500) (lf 1138821)) (node (lf 1333088032240467976) (lf 13691617356) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5704933443) (lf 1080973870188331080) (lf 5704933443) (lf 5704933443)) (node (lf 1121531563521802424) (lf 138003608223776) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1663115) (lf 126453166162010) (lf 8191327254005001420868) (lf 1663115)) (node (lf 1080969475564880016) (lf 954868686333313078) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12691792317210438565960) (lf 8855464093750886432854) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3359011) (lf 16845766704) (lf 3359011) (lf 3359011))) (node (node (lf 117108525670547) (lf 1278078) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 131955086458956) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 1103486371437723656) (lf 6913024035) (lf 6913024035)) (node (lf 3391835) (lf 8190984947447971807240) (lf 3391835) (lf 3391835))) (node (node (lf 6375858207) (lf 136350985551912) (lf 6375858207) (lf 6375858207)) (node (lf 13490512069) (lf 1008922877649223764) (lf 13490512069) (lf 13490512069)) (node (lf 16108085422) (lf 137998775877654) (lf 16108085422) (lf 16108085422)) (node (lf 12886179847) (lf 8191327223218675843084) (lf 12886179847) (lf 12886179847)))) (node (node (node (lf 1409359877) (lf 1106046) (lf 7969885243834116915238) (lf 1409359877)) (node (lf 130303739125901) (lf 125357211877476) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 8855473095452583051340) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3219847) (lf 1130525563267301412) (lf 3219847) (lf 3219847))) (node (node (lf 7527046286980976582794) (lf 1277992) (lf 8781650089261079969866) (lf 7527046286980976582794)) (node (lf 11437512784544503578646) (lf 918834387998048310) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 126452293746778) (lf 16711885013) (lf 16711885013)) (node (lf 3211569) (lf 138004682702958) (lf 3211569) (lf 3211569))) (node (node (lf 12282224791) (lf 109961632628808) (lf 12282224791) (lf 12282224791)) (node (lf 55531042021381) (lf 14362329174) (lf 55531042021381) (lf 55531042021381)) (node (lf 1099008066820260004) (lf 1103463281961631756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539301) (lf 9127067656) (lf 3539301) (lf 3539301))) (node (node (lf 2885984291) (lf 1032232) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 12885770330) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 1130514567211335702) (lf 811059) (lf 811059)) (node (lf 117656804573224) (lf 130851816718356) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 11074183301) (lf 918844284206678088) (lf 7453367408067613327408) (lf 11074183301)) (node (lf 4228243499) (lf 1035944474071318612) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1117009263874228308) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 1103500667102363686) (lf 3293449) (lf 3293449))) (node (node (lf 783713206245867654) (lf 112161730035788) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 9076653868811560468630) (lf 1008906380545622070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 1035953267077333092) (lf 14832738461) (lf 14832738461)) (node (lf 3309887) (lf 16443277380) (lf 3309887) (lf 3309887))) (node (node (lf 118757323341960) (lf 117658214187094) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377182341) (lf 15301853284) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 1103490769752735756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3441009) (lf 7453277314084833198088) (lf 3441009) (lf 3441009))) (node (node (lf 2751766563) (lf 1117004865827602472) (lf 2751766563) (lf 2751766563)) (node (lf 14832738507) (lf 12885934186) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 1130500273828397082) (lf 1859763) (lf 1859763)) (node (lf 136350985674872) (lf 118757322850326) (lf 136350985674872) (lf 136350985674872)))) (node (node (node (lf 9740205138888510980100) (lf 1008922874092453972) (lf 999910180299456586) (lf 9740205138888510980100)) (node (lf 62125695688745) (lf 126455380951142) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 116556689129556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162391) (lf 1130525563669954602) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 1026920781068402742) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 1572990) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340830) (lf 1103464381204840456) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293515) (lf 1130534361910591562) (lf 3293515) (lf 3293515))) (node (node (lf 121506572181645) (lf 131951865233514) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497987) (lf 1026930679088971848) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856929895) (lf 1103475377126588436) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1080987063388209192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174915785) (lf 9150548940839411433544) (lf 16174915785) (lf 16174915785)) (node (lf 7986667575) (lf 134701583253536) (lf 7986667575) (lf 7986667575)) (node (lf 100064618856502) (lf 1507360) (lf 100064618856502) (lf 100064618856502))))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 122056797306916) (lf 1204359)) (node (lf 10994736874783047434250) (lf 15033794656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107586579) (lf 8855392030659290234956) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 138004682096672) (lf 2056413) (lf 2056413))) (node (node (lf 9887797105876965343236) (lf 1035951068658057312) (lf 7969903275824812474438) (lf 9887797105876965343236)) (node (lf 12282388643) (lf 1035933479626129462) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 1117010363385987158) (lf 14564384981) (lf 14564384981)) (node (lf 3260711) (lf 134703329247300) (lf 3260711) (lf 3260711))) (node (node (lf 117108525670533) (lf 12886179930) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 123159530176596) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1103490769484300296) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7969660047360073564168) (lf 3277151) (lf 3277151))) (node (node (lf 12819095703) (lf 1572904) (lf 12819095703) (lf 12819095703)) (node (lf 13490512009) (lf 1117009268706312276) (lf 13490512009) (lf 13490512009)) (node (lf 24696987758) (lf 1130494776001740822) (lf 24696987758) (lf 24696987758)) (node (lf 125354795655268) (lf 82473304375316) (lf 125354795655268) (lf 125354795655268)))) (node (node (node (lf 2483134469) (lf 109964048785480) (lf 8191327237512327004198) (lf 2483134469)) (node (lf 130303739076749) (lf 918844286689706056) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 9150666036628746534988) (lf 117112149942421) (lf 117112149942421)) (node (lf 3285391) (lf 1103475378334548006) (lf 3285391) (lf 3285391))) (node (node (lf 385055) (lf 116558702215208) (lf 130856782774366) (lf 385055)) (node (lf 105015777091751) (lf 954863185017077814) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 136347898544218) (lf 16711885001) (lf 16711885001)) (node (lf 3375413) (lf 1103500668712976446) (lf 3375413) (lf 3375413))) (node (node (lf 7896026205551422750854) (lf 1117004868243882060) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111478853827) (lf 16107044954) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 134699569905676) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 7969732104954111623176) (lf 3457383) (lf 3457383))) (node (node (lf 87650737709102135901454371) (lf 117660629778472) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 99740291233317385788735498) (lf 1035951072483262560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 1130525562327777302) (lf 2056437) (lf 2056437)) (node (lf 126453166161960) (lf 93468555034646) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 1105927) (lf 1026930675263766600) (lf 108863462883376) (lf 1105927)) (node (lf 7449600047) (lf 1008923975818674262) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 16443031590) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 125355869569124) (lf 3288473613) (lf 3288473613)) (node (lf 16711688377) (lf 1116992771602710582) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1080990361923174502) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195205) (lf 1103500669249847366) (lf 3195205) (lf 3195205))) (node (node (lf 1269787) (lf 131951865233498) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 15436071014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801067) (lf 1130525561656688652) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391859) (lf 891813890416492552) (lf 3391859) (lf 3391859))) (node (node (lf 125905692565637) (lf 116555346772008) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480325) (lf 9150503904843137646664) (lf 15906480325) (lf 15906480325)) (node (lf 2007269) (lf 1130511268944838682) (lf 2007269) (lf 2007269)) (node (lf 12214951990) (lf 130851950936086) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 9731907717) (lf 1080980467862077524) (lf 14899675230) (lf 9731907717)) (node (lf 1369155862660497424) (lf 109963377180726) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798001593970114710) (lf 1026938369496268886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293463) (lf 138001058758704) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 1573020) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 13422510152) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818520) (lf 134699301470216) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490125) (lf 1103512765085892696) (lf 3490125) (lf 3490125))) (node (node (lf 990878240020267148) (lf 136349911859320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 963880284776317062) (lf 1117002671636545608) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826572574823) (lf 1103486372243030036) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408255) (lf 9395503116) (lf 3408255) (lf 3408255))) (node (node (lf 100617059360931) (lf 126452293746728) (lf 100617059360931) (lf 100617059360931)) (node (lf 16175079625) (lf 8486511190180933402696) (lf 16175079625) (lf 16175079625)) (node (lf 16577781975) (lf 16845832224) (lf 16577781975) (lf 16577781975)) (node (lf 13422362631) (lf 13288128544) (lf 13422362631) (lf 13422362631)))))))
set_option maxRecDepth 524288 in
private def p35098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c1378f0b23ba060c0d1819f03360c2417b82ad23c947a68f180c2a3bf477c06151e78eca19ea5e9cbdb17a616145e751e5812247148e38e7f239b094c6d48dff1bb6018c07c80e5024a47348f1c67b23c31d9433451df8c7e19aa8eec26f22ba024403680d68cdb19b413f86bd8c861af28edc00706dd47662e785c70aa2081a8e7c5611b6d471e045808d1ba50ef602981e0801309bc048806d00120bf415f915d01ad0de63ba86768013002430e826f01224714121806d1e16187c2e785c70192060c0d1819f03360ef4046825923b2471c1028207057e473c0248085016205ec089803106f215428ecce251b3637346f88e3723af03941f99196a38f3c2c1378091238a00241de8259011a066c0cf81a30306032430e8243238e37ec6eb8da51d260fcc8eb8d11009202d41ec8e8d0ac213144f7519780c6465a8ebc063007203848b7c075018645bc32751c79e1609bc04891c500120ef40db819b033e068c0c1861d048601b43e791c6a3ab117c09751cd9b523ac403183f30185471e0488da900c6474c8c08ea8a34f09bc03687cf857e08121dec26f00da081415f8e68801318741378091238a090c785861f003600ac01791910f9e47440648183034602d405883c702f60f24004819f238d002601591910366187413791c50486023412c91cd00c600248ea8dd71d263a3407c83f3098a15841de91a702c5475610991d31d52053469251d384b202341f6856114ca087c35586370cce030c0728dcb098a385a004ce251b9a37c471b8e3301f2039400451d184de0bec17e82bf0611473e73f82131a29473630e826f238a090c8e582fd057e0b2c6d451cb8056464401781a3033e0f1c6c98db71b7e15842628a64a38f471c6d047cf8c3a09bc04891c504863c2c3e7820123914576064915ca39326544cc858513251f3e0159191005e006c30e826f01224714121916705fa02d40c181a3033e0f241e391c91b4a36846cb8dbf1b2636dc129808d01ca0fcc26287cf22e5472630e824300c6471c8e48259011a3a347078ef101ca0fcc8b951c98ac226528e3cdf91cca374c73b8e7101ca094c04580f900130fcc2628008a38b072411751c385fe0afc17b5107855a441a8e0c2ff237f466c06b51bd8d3e18fe31f867d024946ee12791b980ca45ca8c4d1890d3146de0c68124a36b09bc169510784f6441c0fa51b38eea1a628d8c7770d0946be07c84c502c546b630e82450492025413591a8a35709248d4c1c3045d1bd63ba86e08d131ddc333400982c61a1434486370c7e199c37a80c300120ee28d3c6890e9a1bd28d2c68d0351465607c80632329468e07291a1834e467e061916f0d194676049816ca337174c2e3806b00da0b4c8b4519981920a428cbc0f90186465633286670cd218cc31b863b0d1a1a1433d81a902c6136c093519380a6024430f80e703c202c4015814d02f646460cd9152a31f19f43a6869ea31b049403a918b8cee46263ba864ea30f1a3c3bb8672a30b0f241dc51838efa1d728bcc09522f146061ec83c2a2ff1dfc8bec7790e8945ee35080c30c8619b28bcc26b0455078e0f1801b03d145d60499174a2ef06e40fa5175820605c28b9c27b22e3030c35a916f8eea19928b6c3ef07d645ae775910b1ded45a606880d305f9262e2e885c71332263427384dd1316263c2528478a2cf032406582fca2cb01b48b1c26f22c30704102475980da09bc0e082068c9319243ac515f819603b48aec30905f5456e26e84fea1df01bc8775159803a00bc0f05157809e43b28aac0e70109454e0498170a1a3068c27c42f98bca434217bc2f901aa0bda8a8c2730b35453e30182d902760a7c168514d892a446a367c5e1068e134c223464d8c9a1b3a8a5c1cb039a176a8a4c5dd0966184a8a3c4370c971c24306864b0ee1451609d82d2a287179c30451418bca18ba89fc7690d831de4360513d8be60dac230513b8bca183289cd101006144de2f8862ea26b1df4364513389fe1c0c3bc8724a263046c0bd512f8bc2108424f84d502361122896c415086d44ae2fd84ab224d44a614e81f105691d863b085ba8e0b1db438247158efa1c52893c5dd0c25191e32386cd056d449623087010e171df43855123860e4486147828701ad447e2e785c121bd089e1358226a23b09a411447538c56167c3bd877d0ea5446e304911989fe445e3b5876d0e4d44562ef85350c4a111a889c4852223104c21a510f803200b41ad510d863a0f02885c097063a0f1a884c27d220f1a643ba86b48da31dd4368510580de0e042ff837ea2071d3433e5101838a071c2ed50ff80de0e0287ec06f06fd43ee04b83c68c3317e430c461b8bba186a87cc06901da021287bc2670b310f0604b83c088fb171c23c8b3088ef11f42e58476a1eb140c31350f39a4a131469650e7812e0c5c87350f180de0e5c877c315070143b603480ef21d70e9404250e980d20e7c1c050e787aa0f02872c39f06fd438e1cf840ea1c317442e190df89ae189a86ec60b0a56436e3b4872f8ef21cba86cc4cf0c4d435e2ec85cb0332066c16850d58766132a869c40101ad4346305862d0ece433e3be877aa19b17542e585570aa209c410250cba196317c2438c90a197122c2488c4aa193125430750c78846109401850c589b6430e20d84c6a1834304245848d16e943065b884951749) (ReplayFast.packedGroup 6 0x16fc2e8877b1d82112459184331d7206040ab80e721d51dee74e812324d22cf45b2877b1692137427a8ec28ef712f43bd82e0a4d3048c59e8b650ba206749348ec2a38b2cf45b285d101fa454c0ce8ec309ce054423e458b951a26c441588270b16458c0cd82fd04ca09cc13785cf0b8e48b40f8855316b11dee59e8b650ba20b7c3bd8b62a2c7187c0bd89108b1718743548ddb2282375c8b18dcd041a162c6e8824304de47128b1c6a92282375c8b18dd10422053467e514185fe0bda3bdd2670ece1df43bd914124d71364934c4e709ba2cc423e84a51691499e2f2860aa4cb13f422b84d908f2142464752638ef21c5a3b5c76d0ed549866ee91751b59497e6d4925da2ea376a92dc7790e0549662528508a4af0f1c75e5255845e39aa929c2ff1bb549462f784df0c5d493e75e83ed1d91492e049924aa49b066c17e524b845a08ac01580d522a5492607e8170a2eb06648ba524581264912923c093006a00dc6a98d81248b03f40b9816ea45f0f8405a52218efa1dec8a046738ce61ddc328520f9ba615846f1515f8192457a879d0f319f947562c58eb4a39b09341278e40a393018c73b8e6f239a06548ea519389ce36fa77cc19f05820bf24c5c2131c411aa607e91908b1709d42c5922d04e6187c3d586370336067c0d188d102f6046c0a885090d5226244cb898b131e124477c46a9829a09d491686a9042634c2354ce6104e618dc06882bf040a070471d458b85c6187c2c5857504e61aa40a687ab0c6e066c0bd88e705f223923d5c2df05ba0bda354c58b04e618dc5e986a90346067c8bc87ab131639da3d5c273049e01942cd85970a7e167488491f28c6f0bf416c82fa8b17162c31b87ab0306454c016809322ea289478591790c7e15841e38d719c1e061c6db47ab828e1e9a31bc637132a1aa61088d308c6f162c0c18f0b049e07ac03291790b9e171c31f85610d521e9c8a9802b0032078491a86368f4f48846c981851b2d1aa678591790b1618fc2b0818303d6173c2e391750f4e06440c28e171a0213e423982110d511e9e0f585cf0b8e33f46f1821122161aa62ad91c88c7f060c6fc8185030e374c8ba8da08c6f47244cc853f0ab615e4885920e8b171e9c1088f0b03d645e43d5858b1a1a48bc31b458b8f4e08343d586a914563c2c319824f00ca45e40a691931c46366c6b8808d037203d431f858aa32745e4922808d0112464c6a552458f561aa47858633049e01948bc92451b424734092867d0e9a19ac06183ed07e248fa922c04d0c3e05343d586a914563c2c319824f00ca06e48c981e10302009c015816f0b161d3433e8dc32447049407c80f51ad1162e032866b0d3e030c2c581fc8f57039470d47a794563c2c12781eb00ca173c2e391c9132a1eac2ad85790b12442c8b8922301ca4902354ca2b1e16093c0f585cf0b8e1aa48e489950f561e9c2ad922301ca442c920c5611c1d1aa68bc820d03da490473d824f00ca023435485790b02490e10f80c30d121aaa354c08d049e0194336827f0b121ad410f87750d51490606f8bd301ca35048c98df0a2ab0fc41f680691ab2476c6ad839f00924552917c3ed07e248ba31bc0651e16094c04680c30cce18dc35581b90b9e171c10f85611a4a48bc88585430ab629dc2bc866ca47f39c48858e6ea47b0f0c6ac83c9247700d404e52398372150c0fe52378eca1a7291ac20d04223412319c19f05820bf41358633028e2f4a319d175238e18cc6fc8147028634346bc81a7243e48ce34892318eca194a319c147028648c4319864f0d1a069c680921f1ad948c603282530cca1a6406183ed07e248bc10891f30b0e162c502522f9a4a442c690521f80ca084490f522d80123982915c3ed07e239548858e50a453018c06191e3025d489e228845f09f23972912c5431dd1356604b910b07860f646ac4bd381ca038c6804bcd979a2f4c2bf8bd6a44745e40728df8a443061c0c68dcaa43f00dc03a521d9caa150c76e51cba396027a90dc7770cb945c68b8827ca43346046a452179ba2378c2a1910b1bc1485629591838b76460c396469b8d36484e3bb86aaa3c3478434e52118af232da907ce551a4a47cc0719108a41b0614905c0c3013a19943ba865a8163024402480b0a41315e44ba520796be15e45ac52058c3e480e0a0817aa403187c024804b02fd29d653b857914e9476e1f683f11db9191637580c30c8a19ba321c6990d4218cc321864f0dd2476a31dc63b23ff19a406151fd8186199433486330c76193c37291dba3b601e28fdc7650dc947e635087210dd147de03280671ca147d60d9822ea3e706e40fb5181812246028f8c31108be0dd28f7c02b045d47b6135822ea3d711cc27c51e587da0fc48eece8d22163a2273fc561062213141df47cfa2163b92004c009235a45e478587cf1cfe39a28e6c0f301f246446e94e7f9e1600243e7826f011a39fc18482f705f60ab416581830346066c8e651d79bc2442c6f151d380ea000c092466d8cda030a3d3c99513321e9c2c49172a39719743bb86b69cff3c2c0048e7f0f9f46b48bc826f00da187c15f82fd040a03340c181a3033600bc0d9817d078e1f3c8e98dd71d26472c74651d380c6471c8ee91d304a6383c6f191d71de1477630f817d1ba639c473b91cb898a236a3e7c19f019a45e48e58da0801309bc03680090382)) (q (ReplayFast.packedGroup 6 0x1c496991bd03364b4c96a818300c2030c32e92d0a5ab095c1268e80a5a7066c0c180d500c2197496192d10186095c12c84af1d914b4695b87e10306018433286690eea1d94346867b024a03d495a8d41248a35b2961c15f24e603540708d4123024b0c707465d81b64b3495b87e10336060c068806101364a3c32f865d07121d943bb867b0cce04b4061845108be095c12c8ebb1d9215341c252cda52e06740cd818300c23b0c70b8e7701c2023412b92cd01864b3e33287750d1a4ad2966d297033a39dc04680cd25963bc488583c71dca0c5c76a803b071a46049478d5ea59703541f483ed1dca3c1c964c54d0b354ade95b819d1e094ade95b85878b0e3982963c5a91c8535d601a80371a9249146ba52b781aa4adc962c3f307de45b4959d2b30b354ade0cd8ec7252e4adc73d52b984be39f295bd2b70dca1d94334815f24e6060c06a806100e2023412b80c301c22f4c6fd92b92587158496152c1a52e458471152b7a56e4ae615680d501a20334102802f078e3bd295bd29702be49cc95b85611cf5458606a80d122c14ade15687e101aa0344030820b0a7e47c478592b38a9a3ba2957c2131c754aae1c6836ea3eb14fc103499b830618a417647e1a2ea370a2c3c587255645d40cd85871b5a096c6cb80e12566174c2e381eb05ae01841838da504221f84957458780e2266c2c391bd81c22f4c6fd458793364acc0af9273033a060c06a8061237a08441078dfb1c4a161c3a68693256946f695981832582096c8c6c06123a61c8435081f5001a00148c6499ba56606740c180d5019a018495b92c104b646f44cd91d30e421a848bb81f523ea39da8e9c0610cae19fc8e951bda56e4b0412d92b30306035403080e101b63504922929d1ada37e407a91bd22ed266e95b92c104b64acc0c180d500c2266c3a6866b0d3e07d40fd800b0a7e030c2cd899d87e645b24cdd2b725824acc8ba819b0ba6171c0f582d713364ae4962899ca3c347840fd52c581aa18a4961c4af1c3d266e95b92b322ea066c2e985c703d60b5c4cd52c1a56645d40cd85d30b8e07ac16b819d030601849238e031d86038403a864f0ca619543ba87650e9a19dc34892b9025a2b3c26f81a8a57f383c8858e0aa5731a4c33e818300c204b426d81a8a56f083c95c92b7257b38ec1168e7aa57737e41168df0a573038470d52b7a566057c939819d0306035403085870e9a1a4c70d92b58306069a959c19b25660ac476352b3833645d40308d971b5a038412d92ab060e4ab410887fd255f45d40ce8dbf255e060c8b952b18d1a069a955d175033a36fc957819b1b5a096c6cb80e10306018406a92b1018619943ba868d25554ac604680891b424a7469d52af87d60fbc6db910b1b694ab674082b11b494aae8ba8183034e365a2c3c25503720234335869f018607f429f85870b3645b478352a984ca4932953c0f9031a02341588161251646a68f386868d13004c06186890c6938967128e65012a46a2952c2c1228108b60e1822ca5470f1c71952a1878e3a32345c18f01161a2a94fc1c304891bae36c86eaa53b0244119822a8d170ba40b086d70e421a2a94dc053046a070c0f052998cce030a911d223024a024c079816ea52f02548e2422d812a08c41165295a466069a949c2bf060d4a460e091a6a51f018406d809b00ee4a36918865ea51703e409252898836136c264528789b6330a942c19b2507099417d5281882a10d293fc08d043949f6353876e96632cc4061527b84c6035a0b6c0930c3e098c14880c901d205b493cd15301fa060293bc0930c3e006402b805322c549d6130822ea4e711f46f5807124e60b645785273a2ea174c2e381550d520b42938c06101c2061c0d3812524df479c348526589f20e7c23d46b18c3e171c2e892648cc71ac43908662a4db3734935c0e904720a42934c125001a087a92fc5e509ba45328e2c1c904d208ba320c6b100261c84320519f84c60812353c75b0d4d464e00c804922c706040b74c8fa33e06b2598c74d0cd51c0e30f85090b8e174423c8d9f1bea397472c845709fa323a2c5c14d060911f62c58af105c61c0c23e8d931662050c1824b3188fa458a38bc267095d11f648891750e062d942c58af105c611f407e9153060e03540ce8dbf0c52371c257c5a90b2d11f63819175151a2d942f8861f0b7e174423e8449095e47145b144af967a2d9424e84af166213c48c9447da2ea1c0c6b2858b15e20b8c4d8861f164611f492f82df060e06045b187170902124c2198157160a0e946d847179b76054c67c820f1b3608e4512447d964645d423e46c986f611fa23ec703151a2d942f8858b15e20b8c14e82b924be1b2416f877d16c61d9c23e860c8e072a345b285f1167a162c57882e30ba2048c1588703060a0b7c5b18911238a2c8c20a847d0c1a1da43bc871724d613228e2cb65167a187c2df85d1089244bc2408b310c1a106c273876924c61322381c58b15e20b8c3818b6321d70b7c18247038b162a34158812316ca17c457882e30e0611f48758b2288fb1204413882b16ca171c2e884910926121c5a48b05166211f423d84ef060e0ffc1bd90d316c243dc5ac82630afe398a381c10b167a18343b487790e0643ac8968b22a1d7046c488477b84c645822c5c58b24c237744158e9d024647146c0926902e200640b688270c3e) (q (ReplayFast.packedGroup 6 0x37446ee8dd71ba618a4108822f10aa06cc5e64d458002067c32e830707e6161c0c1808d25ae37446eb81b904222f3232ec3f325b6161c0c180cd00c219749398dd11a8a471c6e9920f0186158488583c70cd2485c6f0830b062e1d946ef86e5255535162c3818301aa03440668061045e4a74116802f036634f46e68089006a083c061917b0cca14fc2a187751bc21aee32786ba8cbb0fcc96d818300c2022c06186650eea193c96b865d1bea4b0c95d465d87e64b6c0c180610116030c33487650dca4b5c970866b0e9a1c7c33287750cb600040cf80d51a8a4ba431492e7098a39c494e865d1ab54ba604580d51cd64a7432e8d52a5cf060c06885cf0b8e13b4275845109fa4b9c7378e75073a154c1c252e78b0e035430f929d02fa258a6a2c3f325b6060c030808b018619a43b286e525ae4b84000819f0b9e171c1b2855b1a8a392472a92e58c5213145a14d4587e6060c030808b018619a43b2869d0cca1dd432d80d5019a150c971822f253a08b40d981f7041e19746a252e39cd639c431484c5196d4b8606a80cd00c20eb41e3802f06160c5c1178e6d1c824b7c91f52d787e64b6c0c180610116030c335874d0daa19a43b2869d0dca19943ba865b0002067c06692d722160f0c1e383c906160c5c8c092e125ca4b8c91e52e5811639346a4803b01394b8e04580610a8647cc1b78073071a48346aa52e180c237d47058e0725bf150c95552d783064b7496b8ebca5bb18a417552dba59a161c06a80e101c6036c6e58e171c3e37ec6a0929d230237e496cd2d71c1d45ee8bd81f6800300046e152d7898a4b4e2b08b3ca59b00040d08dc2a56b0fb41f892bea543035425751958ac239aa5e6c25d00c2038c06186650cd21dd43b286b50d3a0a040fb859d0aee14fc5e65109849e03542cd85970a7e167488481f69c4708bc6fc475f8346380a000c0011c351aee1c0838900f1194e3bc875f0b7507e63b2867b251500067118e61034603842c38183019a01840fc9195259a4ad434886930eca1d3431c86530cf61a7433586bb000201d410881ef03da375c749808b01f2030c00983eb06164a82000c0e1030601840008003006a049c969821103de3a4c061845f07d6356474652d388a2038406a80d100c201f41c492d31c4a3a4c12a91f308be14fc1c28e88a5a7038496852b581c24ad2968c24f04f54b3e1088e96a59b03840c19295258546560fc82ad034603842c3818301a201848a08ddb1d62022c07c91951c5200e40da92c30c9e1dd431886770026049c185845108be115c7528ead073a0dfa8cac5871bb6022c0708183019a01841168e69034e465412a869301861d341f583ef0cc248f475441f98b0e060c71d92471bae376c17f81f8a5870184107803900e9388e71192470b0e37aa923c0f924e1388e0918587034a388c92352bda4621ae2923c5871ba203840c1922f80c246f607c808b0d3e0582711c58701c2060c06a80d100c2187c1588ddd24aa022c07c91bd02f605f471181a700a20c1c3488693253a1d943a68e6b0c72194c33d866b04aa049c0618451245e01dc009838906d20c2c1bf8ebaa45f03240668039007638b475c8239245d46f615891bd0b0e377407c8123034a03840c18061248e01dc32787750cee049c22884f109f64af2923c0c9019a00cc01a803b1aa6491c75c52bd81c2060c03080770ca61d9434881a8a4ab035406681b3037249528dec1230b0e06941c491bd1d720e341c88ebb1d8249b6234850509e146f62c38ddd01f2022c09181a501c2060c0648061237a049c33b87750cb61a340d484fb08120f241f0923b1aa5491e1f080b2a37b034422884f10a0a3b0422c92471d75388e2c382ad05ee0ac46ee80f902460694070818301a201848de81a90d221d94329867b1c46049c1c4845109e21414760845907223aec75c9247862a0dfa8dec61f0b0e05f415682f70562377407c8123034a060c064806109f613c422881270cee1dd43278e230712491c76084691d760e348de5247871213ec0648391237b10241f08eb89c47187c2c3817d055a0bdc1588ddd0246069426c80e100c201dc03e80390422388c956469f8d0e1a143b287770cf61a3c09381a908a213ec278465d806a026a0fcc5871bd6060c71d865d01c20184045928b0cee19f43ba874d0c9e19ac34f81f91a9e491c01a820f00e938ee0708211049e46320fcc06103064a2c33e874d0d3e19dc3ba864f01c2035471d926d231a01d412e8005007246f40fc92b78a7e166a936c20f257946f673e822d1c7938ee0308183251619f43a686af011606e412a821c8cbb03840c180d500c21974045928b0cee19f43ba874d0c9e19ac34f91bd0422083c923926b1c75491e0c180d51c4a06e412a80c303fa479429f859b1d31388e06a929d24d638dc71181a3254e38b28dec0e103060354030918d00ea093c12a825d000a00e471281f9253a14fc2cd8e7c8cbb03842c3818301aa19748c6824f04aa375c94e8dd28cbb161c06a8211041e49b46eb45878b0e035494b92cd237a4b1432e51bd811a02240478d4b0fc34604738465da52e066c0c180610cba39ac6fc80e1237a1f8406151bda52e035412f82511cfa12bc73247e1a52e37e407092ce8cbb46f495b87e10336060c030865d0006491c092825723d146f603880e117a6036c9618dfa8cbb) (ReplayFast.packedGroup 6 0x88c8e78dc6a58b000494b92c51bf14bce6da80f902c14bc695a8e1e86ff0e24228837ea5df1d9431c52eda47e0fb473e52eba5724baa974cd5503f2161c0009297238e060c03091bd25ca4ba49768f0b04b2030c33287750d1a4bbc0d38e16a5df000494b8d55237a161c97492ed1e1609640fc92e5238e060c26292ef2216383c8cb8db6a5df35542c38001252e471c0c18e0b232e36d2976c1f90002161c0d291c31aaa03549648ea4a5d300040fc8d5525ca4a5c8de8587238e060c030819f255e095c06186670eee1a14355816125cf003410e52e581aa12bc4ce8ee525963b52957cebb1d86442c2628ebca37b48fc2628e769aab161c0009297238e060c03092a1255e35546f68dd325ca09640614e7f8ac23af26aacd55167a2d0c95083650b9e171c78585850aa22cea6aace7f1aaa060c03092e703461d7c8de8daca5cf39fc95792a10b0e000494b91c70306018478592e70186096497480f91b414bae73582591d914ba60009297030603340308f0b04b2368473b845f098a4b6c738867d078e1d3418583170dce0db41c68e6ca5cf19943ba868d1cfe07e40008587030606948e181a71bfd39fe6aa92af2542161c0009297238e060c0308123033e475c7358ec904b2030c33387770de24b9c73f8ebca5cf161c0009297238e4abc0c180611aaa4a847648e6b04b2030c06a80d1019a0f1c8fa83171d714b9695792a10002161c06a80d1019a4b5c1e391f5062e377a970c3c907854b6e0308126a3b3032406683c30166356c2628d5e9aab000494b92a11aaa4b5c8ec8e7d1ce237e496292e51ced4766950858700024a5c8e392af0306018495c80c30cce1ddc355821d254200041b280d501a206cc8ec52d780024a5c2c392cda4e6483c6f652c78ac20efa962c58700024a5c6e9818300c206848de8da0a58318a42628962a573095c95c4d55a55e4a842c38001252e471c0c180d501a2033403083c3078e0f548c083c91aaa39f4736825f23ea030a6aad2af0b0e000494b91c703060354068806104ae030c8fa8ddf1aaa00d49068e06a3eb19a43b286e5061600bc030838d23ea0dba95fc2ad04094abe95083f11e154a8695081f8a5571144951c0f9024d47f63af8e168443158411043b784ae003c0088167076e088a0fcc1f91d2d458603091fc9dab442c778427d8ac2495a0fcc27d000203542cb8009060e458494b8e370c3a3b549518a130486070400085871bda060c06a80d100c2081475b82ad058a0ba46e381f90da54a8e2c38001252e471c0c180d501a2033403092ab22e6084c957820525822bc401781c10ac24a8a957c58700024a5c8e3818300c24aac061866b0e9a1b5415682e89dab161c0009297238e060c0308ddd1d924aac0618ed522e54aae2bd858117ad458600080d504fa165c004830715e53b5610986691c5a3b543b291611b5a19ec156928a84fb187413e85aca3b7476c77583e91ded475e76181a11b5945b633280c29a8b460475e427d80024a5c73d861d00024a5c8b68245230235142ce824d04fa068c8eb427d800203542cd854d0b0e4a5c8e3818300c209f47728ef107d245c28ebc24d0c3a000494b916d048a46042ce8587238e060c03083070cda2ba457883b51de945b68ea83071425351600080d5258a16746a24ed59c5a3a7416291609c6f4b541288e6a9a8b1364000827d0b0e4a5c8e3818300c2351412691709a8b00045e6d2971cf509f60008587255e3ad48b082c5057e0692000ce6101aa09f496680cd00c2000470b80e1179a4a847499109036606e41178e768003000406a827d0b3614fc2c38183019a01845e68d451b9603847118e37045e00bc0d983c722f6023c6f14e37a38e374c0dc917a9c470fac1f791d69a8b2f3400080d504fa166c29f8597030601840458d451c4638948bd83eb07de4afa712c0e30b5237ea711c0d5019a06cc0dc8e229a8b022c5e6800101aa09f42cd853f0b2e060c06680610b9e171c070855706ca442c6a281b3000a06e4117923f07d645ba6a2c59d22f607dc1f586990eea16a435a82811d192f3613e821125423a5a000c0d504fa165c000819f179a096c12785a91d012f3606a827d0b2e00040cf8e4904a24b1a13ec001033e09f442ac85504ba097c72448559cc6096c764427da5b64b342c3818301aa0334030827d1cc637b4783916d0116030c33287750c9e215473e822f03864b0c71e48558b0e37b4045818300c245b406186670eee1aac0dc821c8cbb46046b1427da5b64b3413e8e5d0cba0fb41f887cf8f9e3bc232ec65d1cee06e42c38de70116060c06680610186199c33487770eca1aac37282230ac23bc488583c71dca0c2c18b854325563b5232ec5871bce022c0c180d501a20334030822f005e06cc0e183c71c6e3bc4107803907da45ec061853f0a86199477287750d7509f696d8001033e060c03083f30cba0c1c6a288550116030c33487650dca4b8413e8e491caa13b631484ec84fb03545e6827d0422083c7124bcd833e0c1c06a80cd0366495411786291ce213b62628bba84fb0fcc0c180610116030c335874d0e3e19943ba86b5033e0c1c8bd8543179a14fc1f9818301aa03440668ebd1d7639ac74084c5045e00bc1c3827d08a215fc2764bcd8c52022c1f98bbb179a4aee2628e8c90ab00040cf830707e6161c0c180d5019a)))) (q (q (ReplayFast.packedGroup 6 0x4abc72492df1d710bbe04b83c7062e0c2c12585c72216173c2ad899d0322022c03082ef0186036c6ac865d0c522d7c2a1921885df092c2e385cf0ab60644335874d0daa0ec431482ef16be26dc0f88e60876319ac3a686d50cd21d9437285c70b9e156c4ce80611cc63bac76d83b1071a139c1b64d638d7600046b1863b1a9d358e0068ee922c23c2c12c85c70d76442c2e7855b133a06440458061018619a43b28ef923923a147858d63245a3922742c259012e000426e90e725ae0f0c1e380230616035c74283fb0b0a15fc66451c99ca24c047444ef99df21aea31dc0970c75458677485c70d76442c2e7855b001a0644045800122c218a45af8b650aee4b5c5b45161a2c2036c32e51619cc606e412b899d00c24c1c0614ef9812e000431dc0f125760f1a1d8cb5f05de07c44db400d80020ec400692971cd609bc17e82ad059636849238df8801b3ba41d88f0b0d76025c4ce81910116003431d824b04d609841e392af1c923a0418b854301c608448b08eb88c77003435d80971be10f162bf9206801b0ec435d910b1dd226740c8808b00c239f47208e6b04ba003497e863b078900367748e7d1c8209741d88e6b0d76025c13283c7062e00321e2c67b00020bf415691c91b423be473443b18d76025c774899d0322022c03083c504960f0c1e383c9062e47d494b82631cda399401d80e324160ec28fac6bb078a092c8fa82612606353e8c08d4ea6073ba435d910b012e0f1c18b899d0322022c0af80610c3e030c33287750c9e4a84314918102fa245a950c0611cc63bac74c8edb042200ec1c68078a3eb3ba49508e7c878b1aec04b8ee9133a0644045806125fa0f140369297237a4ae406190e71cda47d41e352fd812e000406c80db076208bc01080d6878b3ba417188550d76025c4ce81910116018406186650eea196c1e28df1254318a477485c70d76442c2e7855b237a39046b1c54316bd0f1604b808b1cfa08bc01781c3078a38f41e483d90072027c6b146bb898a3ba44ce819101161aec9508ebd04de09949829302a543131435d824b1dd23bdc4ce81910116018431492fd04c64a8474652fd9dd2131497e8e710d76092c4ce819101160184984930501854c262628e550372022c983c6670eee1aac10e52fd8d76092c77484c51dee26740c8808b00c209ac1308ebd1d1a18a4950c0e3018619ac3a686d505d51aee77484c51dee26740c8808b0002018435d8e7104b24b9475e82fd055a4c1406186670cd21ddc3b286ab0cf64a8497e530581c2383a972c629107620dc06b80f125c94bfe77b85cf0b8e4bfa35dcee9098a3bdc4ce819101161aec07180db1d1a4a746ad53039caa3a34980c21123754bfe2ad921d16bd4bf672a81b904b2022c10e46bb80c202548e2822f1caa008401781b30386097471980c3041e00e4332917b0eea14fc35d921ca5f748c43564ec9812e0f1c0118ec90b2d3ba67748f04a5ef164c97ac59d22e14a86165928b25e13ba6950826d04e2099c12580cf098a06440458ef522160f0c8c083d5078e0c2c0068d4f25ee0fe41fb92f51dd20e3476c52f780c2164c29f92f91ca23a2410892f6a5f301841f7863b1d09353e07180db1a9d3a1603086e50d3a0dbc1c68e4d1d0a06e410881f6801b13140c8808b00c20ec4732923f1c8239b406d803507de084400652f78372164c29f81f70d3a1d94356821c801b0e3400680c2a2c30e348b052f5961613745804e7f812a08bc0108e7ea5cb0b8c30e80eb060e4b661228a129d93025c76483c29cff187404a822b045e035c0e18e7ea54300042cb92a125af025c1e183c707fa4aee01180d6a543131477a522f8b9e171c13982fd0b360b2c2ab4ec987fa035a73fc0eb0491389604a826d1be308bc01783c69aab173c2e38095238a09b42c3c5570b350036334923100f1000606a8587001a038c06d80011bae34f48c084af25ad351622881268fc3165c96485a91d111a7e783845f1b8d19062e885c706ca11fc7618dad1d92354c22f91811cfe320a1decec31aa613146a243b19cee352c26287e083f316a46a78e9323024aea05ec5a91cc9000600680e101b635048c08e0f00024a5c6fc81f91c3e158405e830f167a381c1d883e1162902f600680e101b635048c08e0f00024a5c6fc81f91c3e15840718dfb017a161c8e392d91c2e06846cb80f90c8237c40e08239077919060308039036e190411141f9801a038406a8e250b2d0036000858701aa35540068de122164b2496b400d801a35542c38001252e471c0c180d500c207e40d181a1239e4a8434f910b02ca1a143bb866701864b145a18b3d245e162470f41f980024a5c97292a101aa35548e78f0b04b207e48e18e68a5cb00040fc8d5525ca00342c39297238e060c03080c30cce1ddc34291c703060592275c66b0e9a1c7c33387770de239ac737923f1bf239dc73e83b90c520f2427584fb09fa39d41ce8408a5e719bc06152f19b7e13146db52e99e0e13148b5400d9aaa00040c180d525d2068c0d091cf001a1a7c88592c9258a48bc97852c59b8e0fb46db469f834235542c38001252e471c0c180611c1636d497980f90d3d473e8e7825704b23aec9648ec8a39f4a5c7358e6f25924ae2006d2e9034235542c38001252e471c0c180d500c2030c33387770d0a1aac979910b25924b140b0800d01f2) (ReplayFast.packedGroup 6 0x25c00683c7062e000427a830b09f2114404f82570116063c03080c30cca1dd433487650dca088c32d923c844701841b6838f071a141476940bd831e0034045800100c202f427c845104460ebc76e91eb1b6e03e4093867b0eca1a1c0b0474584e24b221d7c00d017a088c00084f509f6063c1f683af076a2c543a28827076f0edc33b8775234a387a413c2711df11d16415882700020b8c2e985c71dfa39348ed87451cc647ac15882d715193bf6171830715e13be61fc85969c9b099c923422387d23bd205ec09f04ae063c006808b0002018406186670cd21ddc3b286ab0cf602f411182211dba47ac9558db6844702f404f82570116063c03080c30cd21d9433d800d000213e422883b71c9a4b84111865d1dba47ac6db4e4d84e24aca1dbc00109f2114403092a30e89088e006800109ea13e4228809f04ae022c0c78061018619a43b2867b0cce1ddc35582e325c206e411183b30cba1d141db8d4f0b260fe41838ae29a9f018429f92cf22f50ede13383b68e8b3bac8f58dc68cbb063c0458d4e876f0b8c00085d30b8e12bc775806f23d6491c16b8dc705621f7a05ec09f04ae022c0c78061018619a43b286e50cce1ddc355800d000202f411084f909ea11442a283b706d915161c785051ddd0ede342808b001e0582110c2570116088205ec5451dea027c12b808b031e018406186690eca1b9433387770d561a140068001076e02f413884f90cba13d22a2ce4d013e095c045818f00c2030c33487650d3a199c3bb86ab001a136477c8e551d1a06e4108822323e6144c2b185450e8a1de43bf862b136d3be604f82570116063c03080c30cd21d9437286670eee1aac342800d00020edc27c84f508a20db41c785051df9393672682631dea02f604f82570116063c03080c30cd21d9437286670eee1aac342800d076e02f2726c3650b9e171c7268ef71dd3099c2c34e4d813e095c045818f00c2030c33487650dca199c3bb86ab0d0a003400083b7017a13e427a82670cbb11441b68505071e3c0205ec00100c213e427a845106da0dd41c7853f0b361414780409f831e003404580bd075a025c88583c3078e0f2401783171c9a3ba48e28e25045e098404f916b1ca23a247668211007635648e592d6813f442c1f88edb0cba4a8401d928d013d3ba604b83c7062e000427a83c3075a0b8c0af861f247e39b41f8838d1cfa460476483f502fa099c18389189c9b000427c8451012e0f1c18b830b005e442c17180611dd24714712822f10aa098406186650cd21dd43b2864f0dca4a8472692dd1ca13936030836d06ea0e342a18e4c9dd3000404b83c706160eb4030923f1df21b943b286690186092c76492b8817b063c0068001017a3ba48b083f123b60fb4976806f23d602548e292c524560ac47078e3b1d1a098492351619dd2097c0c7800d0116000403080c30cd21d94372867b22c24a5c73892b71cde47ac9558da0a56f4a5c1888ef98002018427c84f508a20db41c78ef8a2c33ba40069161256e4aec006818f04be022c03080c30cd21d9433d92df25c300040308e5123d6367c955d2ab09f14b7e12f8061018619a43b2867b0cca1dd435a82e3000213e422892dd23d64b7c108827aa5bf0184956812d1b494b7633287750d6a3a2410892d784be09ea95dc25f0116063c03080c30cd21d9434e86650eea193c1b292bb1caa4874746821103ee001403a52bb8116018406186690eca1b9400083111d0a13e427a845106da0e3c72cc5051cb13a161888061018619a43b286e500023a1295bc09500024a76130822f0042491e07880d6a2c3097c045818f00c2030c33487650dca00047388e41248e39bc8f591611b41491e000806106223a162a18e8506e93ba600680bd05c600042e985c71cfa3bdc04a91c51cc63ba48ed83b523d60b5c6e382b115193ba673e8095238a398c1718855031e022c0008061018619a43b286e51dd23bac8f58dc722c313e407c82b108a248a2774c00106223ba41c78f010a0a13d2774c00100c20db4742c45109f102f60c7808b00c2458494b82712592165c7378e851dd21b943b286690186094405e51618002063c38b91f522c23a148f591c91c8239946d0921984224636158918c9d0b3a146aa8e6e9d0b0d941f48e84a3eb094412d8e42a2c3000438b818f0116018406186690eca1b9434e8ee923ea39bc8b0826d256d47d627c8451031e022c8f591c91c82353c6d051c984da39fa8b0c0611ca239bc744809504da08bc10881b303ed3ba600084f908a213d40308ee906220dd41b6853f071e166c1368ef98a0a39d2774c3651d0b35547384d4f81f20ac491446bb8b0a2d821dece5d1e0e173c2e38ee50ab60ec62a18b5885df098494e400d9e0a3ba400086bb001a0bbc6a783b101b60ef4137863b00110ec60068ee90d760bbc6a78f0b04b2025c4ce81910116018406186650eea196c742800907620ef2742c6bb05de00046b1c2630c75353e0c8808b1d0a098c6a78d629d0b358c000809700da036406b4d6384ae267403080c30cd61d3436a92dd133a095c03080c30cca1dd432d80970cba0ec6970923a85df1aec7748d6305de0ec406d83bd04ca353a1d8cee90d7600346b182ef1e16025c1e383170616092c885899d0322022c03080c30cd21d9437283b104ca472497c854324590ec67748f0b00c2)) (q (ReplayFast.packedGroup 6 0x48fc72091c104220e24951808b00c2030c33387770de20edc00685970b26032c6a7840b00224612955c18f030a380a6aacd55076e059696a8164a54716741404d5586ca355473d52a184d639fa93dc6290b5a32ec2e785c7197a15dc2a98cb6a47b0edc74b522d842248b2917c08b242301841089172a40f00048e451e3a42232ca8f0c6290a8632da8e0c08b00c2030c33387770d0a19943ba864f001a390410880790006059a8cace9308be3692775c6eb06d93b5665e8cb90b0a32d2413c8271e153b4e8e682551c850ede1db826300da00340008815248d3b3618892c69d4b117c093489b99060dcc2c28c88912f063c0c88ec2876f0edc132800105f60bfc8cd800d112e03c431d871701ae39547858095113615847204897876e003438b8f0b04ca000417d82ff2336225c752910b01e23aa406b8095113615847344897876e099400082fb05fe466c00685cf0b8e0d941108f0b0ab6150c44b92469a834784061493184aa45da1dbc3b701e2003400087171e1624c475d806f22163af46a080d704c24b4c7354d41812a465444d49319e1639242e785c706ca150c2ad8b3a876f003400085d30b8e063c7758d4109ea1c5c27d8ed31262442c8f582d7258a0edc91582b1159e16245664931800213d4006815f0c3e476c04b83c32302439c28283f502fa3b34770839112613b4e00084f5001a0d948ed80970786439c28283f51da62bfa6a0c717133a3c1c1f883ed1daa3502775c18f0116018438b88551dd6030a8dfce7722f703c472c41658116018406186670eee1a1400681649dd7199c3bb8685031e003404581649d931b8c3bb86f09cb3025413080d69ac7025c1e14d419dca18cc77547e1851a035a319c62916850ebe72082ef1a91027e6a982ef1cd50036000809f001a036407080e301b6380c6fd8d4104ca0bec04891c0801b0004319800d23a246fa006c633001a000427a807104c60ebc8e182fd059614140ad43af84ea0ebc31982630fc200046b1809f249e3962319c3af001a000427a84fb09f211440af91e30aea3b2490388270a0a18cc88591eb0f4e48b491792b522f64b12917c08b00c2030c33487650cf64c046d280f925b518ce2e385d11ca2382c744847b030a18cc75252079d92003400084f90ba6171c13282fb05fa0bfc8a24ec9a3c615d41d7809f1d763b24885924ea3c73c2c38b91bf239f3c2c8e5c27300020bec31b8308a37f003404f800109f213d41d784fb08a23aec70191eb030a36b48bdc0f925b6458633b8775234939668e78e589d93215472cc3af001a000427c8451013e022c0308ebb23d636b407c818d0b0f030c8f18126875f003400084f908a213d404f808b00c20ebc2c38e591e1600241f88e8122f6380c129838f030a030c33286690eea1d9432786e500ee001c1b64e5986ca003400084f509f2027c2e385d10a0a11ec9178ec68b0f0ebc1b2800d011601842e785c70b0e3c2c2ad83f11cb2209c37287650cd2030c0c28dfb1bea150c10889ae8b0f0d94006800109ea027c2c3916107d246fc1c7854522f609cc76451bf86ca0ebc2c3916107d2003400084f5013e057c30f861d095e033c139826d1d7a46041e1824502fa0fd446a44af86ca12ba2c3c5cf0b8e092c2c3516186ca003400084f5013e173c2e39161071e45ec1398586a2f714147605161875e0d94006800109f21144045806122c2030c33286690eea1d9432786e506da0c2c003831121f601e474682111ca9458604f8185095e09cc70144af8b9e171c2c343af86ca003400084f509f2027c04580610b8e17441d78d6304c612bc78591db22f609648e580c3237e458475e51cb82be06143d38e03238b0b2c17e51bf8622098c03684510002018433487650dca0dd429f8207004e03c41e2517ba52e13d427c85c70ba239ac8b0c50505fa0b2c23d44af84c612ba1d7c365013e0034045800100c2088478583f122c2396437287650cd2030c0c283af1c1e380c132863a875f0d941108f0b07e2022c000916100c2003472c86e50eca19a406181850dc21dd432d815f0c3e0eb41d78223013200d404e83b322d705f44884e5987e20d9400084f908a213d40308e5906160c4487d921d0a8a0dca8b0c24b04b2097442a82fb1c820bfc04a80f1237d39661f8800109f2114427a806106da0dd41c785431cb13bf62ce8b650afe35624fec9fd140216145044d59a40e2d6a413c25304ba390a04fc00d0002174c2e382e3013e036407080e301b637ec1118d410122209c1e28d591c1e382c6fa806f23d6393416b8ef99b2e387c774c2b11db715845464827813e038406d8d410122038c6fd822301b200041e29181075d0f16036927a875f0d942e785c70442156c7078e1f1bea15841d842239bf20bbc6a042218b9e171c77440bd8d56088204fc00d0002187404f821b017a0eb404b83c309ea088c1d783c51ac635644138efd013245ac2c4824514550f1604b800d078e000427a80230436057c30f861d078a39346ac8099048a05f446843c5812e0f0c88583ad02be187c2e785c722d6156c6ac809907f205f448983c5122d0ebe111800d017a027c1f883af012e0f1c18b8023000213d41e1821b0c3a39348c0850507ea091450a8ed3871e0e3476943af812e00341e38317000213d41e1815f0c3e3b6c1ec838d07ea05f44804223817a) (q (ReplayFast.packedGroup 6 0x5c4079816706ca476c90884ae8d3b17442e3836508fe173c2ad808f1dee36dc778921d08be2232257ce8d255a36948ca808f24510ace1b285c70b9e156c8ed800d1bda378c6e882b30a86023c0068dd70422038c7428de70c5227fa1c0c00d000212bc1c0806d04e21d146f08093233a05c406b80fd0d390e062578165115e45d436e8165095e22bc0499175000246740b38171003e03f473d826d01e647d403086b509f211441c08e411b3e395404681270cfa1d34335917701850e0600086b509ea059425788af012645d40b38171003e00b48fa8d4f0b2635ec108838122f535ee744838187fe0e026a7c0010d6a13e42288165095e22bc0499175233a059c0b8801f01fa39ec13680f323ea018429f8d7b0422388c8f9808d03721a846a787210cfe45dc6db82b1025d45de0b2800d24e60ed42744d7b82ca3a5a35ace6102ca12bc457809322ea00048ce816702e2007c07e8e7b04da03cc01691f50d6a0844711917b22ee35ec8c68db6a2f746346da51778b8e17441c08387073a11e26bdc1b9011a018429f8d4f23e60fac3508dbf0e420ac48e946b582ca3a3474492ad1b4a1ad404792291af611441c34e7b800238de06b869d8c3e1a72711d18d1b4135ee73286b50372353a457d1f5001a00046eb8de31bc237440718211115e13e42398d9303264632457c00d000247246e981b9011e375c10880e300c203646f38e231a9e4bda257c0010c3e0abc049919d02e2007c07e84af04e2035c34ec0eb030112be15791750dba05940b391f5095e09b434e8e8d0dd3395490c8db68dbb064c0c48d968d3b0c441f4808f23ea024c000817101e645d403080c30cca199c33487750eee1d9432786350cf61a7431d86dd0dc3367c91381268dbb024c000817101fa03cc8ba80610372004c01b8d7b1aca084415891768c77024c000817101fa39946bc921f1c810f0e27c8e7b09e90ace0c48dca855f00346f5427da5aa38dc7324165801a49cc0008717055e3774785809302e200b413e82af02ca098473542af8e2e0004157929704c6088c31d42af801a000415782b3012e442c1e38de1005a05c2159c2af0e2e2154006927300020acc11182611e160f0c2b08ef4878745d47388da103260ede049800102e203cc8ba800d24e6018404783ed0ac239046d082b1024a19f43a6866b018603846fc42b3801a00046f0918500de45ea157c71710aa00340008061076e13e422888af075a025c1e183c7079200bc016830b062e454c6ef8ded1ba2485c01d838d07e20dd437086e30dd21dd43bb87210dba18d4350833b067249d400692730a1e01848e38dd3037247cc91c8013041e0acc1578419242922be00083b709f2114427a83650e2e21542e385d1115e45d473dc4a508f522be1b291db001a01846f68dd11bc646142a18311045a0dd46e686e9036a083c39086a103ed0ede2e387170b9e0d942ad8855001a000403080d9076e0eb404b83c7005a0c2c18b91531bbe37b46f39217071a0fc4314836f115e1b943b286690186036c8c08d3c876f171c38b85cf06ca156c42a800d24e600042e985d123b646fc8ba822305ae11fc1308895011a0edc2b0921d1de236dc3148e7a876f024c000817101e645d400680d91b8e1a7c73182b1076e48a28dfc5c70b9e0d942ad800d000237b46e88de7230a03c43148543012a098445680d68447187c1115185801a4b3273fcda124e237e231dc00d24e600046f6863b241d39ee22f8c9c912b171c2e783650ab639dc4d488949bf7064c6e38db71aab15846d04bcd856204924d4ce7d0a86390244ace7d1c82368431482b115b51c7e12d8e408447024c8ce8171003e03f406b80e90301065e37a864e82cb00340008ddd1cd6024c8f7817081b3064c0cb8dbf22ea379a006c16501c603846fd8001001a059411180d9102a0f1234cce491e16173c2e3855b1d76150c6594223844600340b280e1167a1c7c88592410d323c2a38fc00d0d32173c2e3855b16761a640068b3d168616140b283b781c2387a111c3b702ca036c07082228d57173c2e383650a86156c44a8cb70c5246fa34cc717076f05940b3c0e31d2d059600683b702ca1a6438f8f0b0012059c355922a8e3f1a641db91ca8d6b3a341f58e928d5708444d44699876e0034274c30715d1059e8f28e9882cb0edc006923d02ca059c91689a882cf0594000827305fa059c15f8eb482cf398491e8167049a00040b2828184e60bf41568061042245dc34c87750d6a0a042ce859682cf00040b283b7254239ea0b2d2ab0116018491e83b702ca4a5c71b80c30cce1ddc3558685179a00340b34165a556022c030816510aa030c33387770d0a1aac274800d10aa4aac0b3c08b25ce059a274cd552556022c030816510aa030c335874d0e3e199c3bb86f10cca1dd4327923d076e003400091851d763924735806f221639fc1088ebd019647048788eb900760c3c03c83b907120e441e483851d821024228846909f613a476151c18b9e171c2a951859aaa4aac045806102ca215406186690eca19ec1db800d0c3a461473192e124f639728c2d2ab02ca2154917923c9aab39840b292ab0116018442a923d04224bd42e385cf06ca156c0068f0b0a86478c76a4165a5560edc0b283b7000235548e48e6a9aab4aac6aa923d076e022c0308251018619943ba86b5240e) (ReplayFast.packedGroup 6 0x3b0c74e8153078711ec27c42818b8e1c5c2e7855b0ba6003c16b82811caa36dc77b921d077b0ac4545428184461c5c6f5800f0502171c2e883c2876f0ac46da8dc70d6a0ec21c0c0011a1233e47748d3484471c5c6f585d30b8e003c16b80bf000234347358e711c82368473e806901da0ac41f6816506ca088c27c84510cba0e7c6fc80dd1a960dfe0248084844739dc8de8629159d05962e785c71cde156c4d48a8a801f003c38b8deb06fe47ac1b28223017e059475e92af1e161584902895c82cb47ac1b28deb238e0e041db8e551c1e1f3c032899d0c664c241cf80c302ca03746ad43b7a3d60fb42b08825167a131405e8e170eee199c06180dd1abe0e7c0b24381a3d60d94974920512110dfe2e385cf0ab601ac1bf8e551dba3bdc2a18d5910464484577437f8b8e173c2ad8f0b0ac22d649128e6085030a042b08b650c520ef2140cf07098a0a02159cefd16c10abe0a38ea8850318cc78542238002173c2e38d091a4a34d42b08b3d21e647ac2ad83b11a41059e0a38eb0801f39c438b8e7d07da390403280011a1a03b46e980bf238e187c2e785c71bf2003c06180dd1a9602440248165073e154c91292e31cee13d41fa92030165059602480ed00d60212007ce7d07da390403286690eca1b9400791eb09f239bc228831113520dd2007c6670eee1a1473e83ed000234340768e411cd639dc26281630d56003c27540bf817e095c12a8e48817f1c7c735400d898a3ac2000c00d02ca02fc00091d0817f0abc0b2800d0002088a006c00106fe025c1c0837f012e059400680bf1ba609ac6f840bf856600346eb8dd104220dfc88583ad02ca173c2e380bf1e16156c90b8993230246b205fc167017602fc0b2800105010dfe0b2800106fe024c0b8802b23da0dfc8ba83b71e16059c00692730c7e15846b843b782ca0acc8e5437f8566059c05d80bf02ca003400080611ba2375c108837f012a09ac11782fd0366441a1bfc00d02ce02ec05f8165000246141408dd282cf0dfc0b28167000209bc17e82bf05f60edc184800102ca088e1378222876f05940b3800104de0bf415f800d1bb5059e0b285d30b8e0edc1e3917502ce151694292a905fe0b4a1e3c0e1001a372a1dbc1650002174c2e383b704960bec17e82ad078e024c8ba817105a600ac07982ff045e3b4c73f43c782ca000412582fb001a374412792531bad0ede0b28001076e024c0b8802b23da0f1c159800d24e6151478584af2456162410889b68a8b0edc049800102e2007c8ce81650d5209cc71b43c7876e05941e3826b0a8a02340478e708a8b003493982b302ca0edc1e3826b04e612bc7858061018619943ba864f0c7615849808e54878f024c000817101e600ac8ba816500c20bf411782ad1cfe023406186650cd21dd43b2868d0cf6069c0928d96876f0acc0b2800d1bae378c6e883b707da473a1dbc211001a378c04791ba8567059400680010ba6171c13282fb05fa0bfc92e82d282cb003400082b31bba024c0b8802d24ae003415992611bba024c000817101e6007c015816502ce49cc04783b71c924a5c735827d0ac23c2c138869d078e01842a280c28d3b0fa43a28eba8a8b018433487650cf64afc09243b7801a0acc93083b7078f061c70143b782ca0acc740800d24c23774049800102e203f46c08167243e193c3ba86770cca093c04780f300c2030c09383eb08a213e476142b386fe0aca1c0c171005a0f1a1bfc00d000243ec01691531bd50ace006927307020edc94b918522ea37ec1c083b7252e4614049800102e203f4079802d02ca059c8ba92b90566018403885451dba36dc6c38e71006e02341bf80c3133a1a74778437f80da018433286690eea1d94327867b06fd15161c083b7252e4614049800102e203f4079802d02ca059c8ba92b905660184038808f0a8a030c8ed83eb07da3c1c34ec4f908d2055a2a2c00d24e64a5c35a806d00c2199433487750eca193c33d8f0b0ac239bc6bc803706ff01dc1bf8126876f0acc1c0816510aa15148ba86dd02ca0e0415988550a8a059c8ba83b70dd247721dbc38110aa05941598545076e1a741f68f0a8d3b492c0478093000205c4079816722ea018406186650cd21dd43b2865b0c9e19ec34e869f1aea026c6a48075046a262a34fc08f24211a760308da5179a390a1dbc3b71e15151600680011bda46146eb8de31bc2374404783ed0a8a064c06c91eb1b25151610880e3001a49cc03080c30cca1dd432785451b260ac46a0857722e1151610880e3001a151407d921f1ad115160378095001a018496180751b9a00cc01d81c300620c546ef42b387020594006927305664a5c8c2917502ce37ec8c28093000205c407e92b906ca476c030869d0d3e39c46c3808d006e030c33287750c9e01dc2a284f48d3f024c000817101e645d495c800d24e6018404786b5018619a43b2867b1a8a13e234ed185012600040b880f322ea0d948ed800d24e6018434e808f018619a43b2867b0d6a1b842b0869f024d1b860308ea51ced1ad66aa8dc68d3b01847388db71de2023422f8586895f3a3473285611d310ace1c0816510aa0acc8ba86dd02ca0e0442a82b30002171c8ba83650ba20f0c1c0885502ca0acc049917502ce00040b880f306ca476c030869d018619a43b2867b0dc20e040b28855056645d434e80930002))))) (q (q (q (ReplayFast.packedGroup 6 0x1b416c877a801f37ac0078ec68c7f09b42cd438180d20e0231dc4f5078f13c40d0847a87030134042422b828e06920b3c6bb1ab104a62bb8cb6801f04a400785d30b8e0c1c1e381671caa0e0477881a105ae18ec6db4167878e0354066800f060e04a42e985c702ce068416b863f045607f411a867f1bea18ec6cb467f8ba6171c16b8ae923ea063c045867f01ca2bc41da86850d32367c031866d0af22bda34ccaf100ca19b48b98579041a2a941588d9a8d0b398c71e8065041a45ca33fc5d30b8e0b5c72192ad14f918fe2e985c705ae0c1c8fa863f0cfe37d477c8df88cff2ba40c7808b01ca2bc41da86b500c6030c335874d0daa19fc2b0863b1c8119fe0c78e6305620ba231fc4af15e116265748af1098a13a62b08f06878f003c183812923ea063c0458001078e349472a8e8d1dee383c03280e507023bc4274809909ea0874349874d0cd6455406144e99d1a383c072808b0c3e05f4496892709ea162427d8c8e87033bdc3148af6843b13ec0d741fd812a18748d5822a825308741368095045e070c0d9800f025239547468e331c1e019410680e522124722094c00f043a0254136822f038606cc010801b0b9e171c8e480c90b360e040d081290d0a00046848bd3246a019488441298a7e06cc017802123ea063c00085cf0b8e34447218da5255a019407c81fd0aae1a84872872108a219fc0944381860e00bc01091f5031e022c2e785c7034a0e04274855702724392274c0011a5a0fac0008d0917a648d48dc421d9dea087406a859b0192034400785d30b9e171c183816703420b5c274863f00921a162ab865d873e021231fc0011a1233e431dc2b114f913a600783070501059e00781671cba1314274421d801e0f1c0008d2500d20c1c14080e7009218cc27a80850b9e171c1cf83ff043918ce5748af70c3e3bc427384dd15ce496457543c7801e47d40c7808b060e0f1c7218df501ca1fe45788ae9076a13140618e5d0cca13d43ba84fb23490f1e007830723ea059c27a84f908a20ef407583c70c660124574806915e20ecc57183f5010918ce28280011a522f4c5788ae907660ed4571865d07c20fd467c8d1d15c247ac1c58d20878f003c74b43bd8c3e05f447f43b7831e022c7328d4b1bf2037c0d68927123e1a4c1da8b30844319ac061416780ca003c18391f5031e022c110838109d2131470b80e515e20ed4061866b0e9a1b541748167078d0e0674982af898a2ba2140c61d25b1088600090f315d108762ab8592801f003c6f5409f800233f41e590ed1bbd003e00780d5019a00042e785c7013e087468c871704420abc7354221843a1c5c9278f0b10aa003c72492551d7a000468c809f030603240688561044206943af839f06fe01940458d5301ba490a110c0c9034202fa10ec5d30b8e1c5c10e8e5504420b5c6db82b105010abe117802f07010a0677b85cf0b8e2a4c54685850aa62a2a110c21d00020abc692421d8e2e215404f800f01aa033430f85d30b9e171c11082d7043a08b4177822f02fa00bc1c0808b0002342467c8d351a023414678806505620fb401f80dd11f648341d988f2843b003c2e985c704420b5c38b809f01920344140839f06fe08721d8c56115e10ebe03292a6843b174c2e382d70c3e05f41d8821d1cc60ebc6e343b19c8236841d7c2b111d10e062a990e884431c5c04f8365001e035406681a1017a0e7c9028221003608bc0b2422181920344042416582ca2424974821d8ac224420b2ce7d258239da05ec0011a6a43cc3198d2c813f022c007818323ee08848ed8855017a3af47248f0b1d764954188854302ca36b407c821d0ac239ac04f822d1c5a00fc00986350eee199c37180c323e203748fe421d8b8e39241108f0b1d76150c2e7855b16b1059672482211e163aec2a185c70b9e156c30f812323ae131434c85611cd60bbc0be895a817b171c00782210b9e156c2e980bd1caa3bdc90e838104423bdc0d08ef10c524bfa05ec00f0442171c2e7855b23ee022c06a80cd0ba6087416b8f0b02ca086c116822f03660ec41db8e511b3e37d41d78e21062203e401f80dd002602f404d43b78562370a1d8ce61244a2a2a0b2c5c70b9e156c0b283b71cc108760078221034208740a38305001a2ba21c0c2d7077a36da0b2cedb02c90a0600083811a19088e07680d6801f003c04a929c843b171c2e7855b0002342469a8d2121e6478469640bda5de197a007c5cf0b8e003c05e8deb031e063444b8ebd1c9239ac7858dad23d615842ad83b11d7502f610e8ddd0326036405e8d92843b063c0c688971b5a02f68f58220801f471c000861d001e1c5c6f58223050201bc05e8d191d7a3c2c0768561073e021402680492402091c47140bf800234641b2806f255e0e7c042920112b902f62e985c705ae02fc05e8e551b6e3bdc03281b901f20ac45498a8d0c52161477881fd09f21a8422887210cfe04ba05ec5d30b8e0b5c05f821d017a2cf435a856109d70ac473140bd870208741e384f908a213ac7318d9f017a018c07c87770cf2049a275c0ed00de01941588dc7258a02f43bb86670186365c1cf80dd010a012469d43c7898a4bc41588e5c843b1f745428a8d098a1ad42b080f91cc63c1c0dc84f908a204bc33e874d0d5e0872140c2230e2e37ac2e3800f000217441408d191d7a3c2c2b08699098a) (ReplayFast.packedGroup 6 0x9c406b43c7811e036494b827d060e003c8ba84ed078e0fa496287451b6913b694b8067109e36d43a286b4835f023c8ba80011a222f4c67c8d0100c6064c2768cf501ea16240ce8d2d07d6030c33286690eea1d94346867b035e049c26d8ae88b1300048ba8cf900c6023c0d386910d261d943a6867b0cd6049c061845107d613e469644ed8c3a491496c42af855e3b1a174c4570b0d0abe00791750ba6171c16b80d9060e000430f85bf0ba20abc6928e551b6e0a040a682b11b0e054c2248eef152e10cc8768ece855f003c06c91750ba6171c16b830705d2054c2df82ae878f45d46cb8da50312468a1d0c19d23390ba6574815f08fa0ed404791f522ea08740008d1117a633e46808193234105b607a812481b30364007816d1d7a3a740008d1900da4a5c7358e0302be4984131917502a63b0438b83a11e163b0c2b086b082db036494b806d001e45d40af85d30b8e18741e3830505a205b423e877b233e091c174801b248a03a404284e9875205621e3c0d904c601b4007917502be173c2e385d1078e11f48cf820b005600bc8a9819d05d2054c23c90e50e2e1542174c0d9252e0ba21e3cef501b2098c1e380ed001e0a0403682d9052e05340a98085252e45d42e385d10e2e43b41d0839f07fe11e427684e91e0a16243588e1a8b133c04770862908be3282274c4e90b1237e42b08e1e8b1316242b08f0a8b1316fc30f85d1089239f46bc8e751cda18a427e843318c513b62df861f0ba211246e386b51aca36ec6df8db10c5210cc63b44e989d239da275c02d06c10f1e15680d904c64a5c036800f22ea00046928d0119f23434047818900c6095c38b8d3507da158407883a11a5a18a416c82970b3a163c3a587510eca1b6433d86b324d10e86049819d248d0dfe0168019074a0d7a176c0011a290ba60008d2503f334342b087171a69036600780d91d7a000468c80930c3e07e41778261045e00ac0b78181029a3a720fcc15f22ea174c2e382d708fa39ac0f4c5610e2e3c2a0b3c2e915d1036600791750ba6171c16b81f9050203b4034815f08fa024c30f808501b20bbc130822f005605bc0c0858b029a2ba414b83f706fd036600791750ba6171c16b81f900d203b414080850e2e215404985cf0ba20364182816703a643b41cf83a902b20c9407e803082cf07e40768069050202140af847d22ea059c1fb81e88503012c14041e989da3aa20b3c093052e0f1c06a924881b307e407685d30b9e05340a981e903a60a0406c81668503024c30f919281b301a40af847d22ea024c2e785c70ba20214876839f07fe0c9423d84f10062036407982ed1caa36dc158828085db0bb435a856109d60a02176c8951cdd059e0fc85cf0ba607a40e9814d01da01a48ba821d02be11f404985d10b12012404290ed073e0c9401880f305da39546db82b102cd0bb610e86b50742059e0c985cf0b8e154c092867b0eca1b4c1768f0b0af2059a2c4c61f0c3a091c0c0829501aa46720f4c1f9029a16fc2e7861d009a43b429a81e889db2ba435a83b307422a520f4c0930c3e07940f4802b0472458a1e3c61f052e0a6406a8239030246721d0c2b11c821584731437f9d520ba61d98da9152a0ac472342af8c260b82140c21d024a19ec3b286d305d108ae0ed90dc843b018c0328d9e83f3057c23e9175012600046848d251a0233e4032825b011e062415887171a6a0fb42b08d0d045a0bbc130822f1a0a33c401580dd007e482c8a983b3033a2b3c3148d2c801f003c6f540bd87421542058c02f06c1003e76380bd060e003c94b80010c3a02c4692828115ee2bc431981f91dee15e42d68af283f3012403682710e8a08ac2cb40b1801e01b405f80ef055e197400780bd060e02fc0fc821d06fe024405f82af01de4a5c036861f0b7e173c2e3861d0ba243b404283a90a6a16241de8243016a02c41fa817b09e2050423d43bd838207921d8c13302110dfe94b8280843b03bc183929704fa01b473e821d073e0dfc1de421da52e39946fc84ed1cee03941f680ef031e471c03685c70ba239bc03380c30cca1dd434683b10092087427884f5034211ec1dbc3a901090ec61f691c7031e39946fc80e500ce030c33487650dca0c442768e770c3e05f41db84fb124e24b4278858508a20dd20fcc00f017a02fc03682710e8a165c0fc822b055f187c30e80492402013c1f3890912220ecc481422b81de171c2e8808507520ffc31d41f984e2165c2ce80ef0e8a063c183929704fa471c03682810132024406b8ae9098a07e470b8ee525960394033866c817b1c5c05e800f04c601b42e785c70ba202fc076822b055e1544103801b004e021492383a907fe0f1a157c0ed04c64a5c30e8297052a0c1433f8685048d08ae076861f0c3a0e7c0428017003a0124027924721ca0f9c277840882cb0dec23d40bf800234c205ec00f252e471c03680010b8e174444b80bd1a323af47358e031d8603b41f584c50e2e3c2c9758561113202fc75d8ecd0de61bc43b287770dca199c06180dd1aa61904024808502920e24760847508aa226a05ec00f04c64a5c00080bd1a4a3bc438b8ef725ca08ac75440bd801e4a5c38b80bd02ca0abc78383b11ced0596131929700da187c2e785c7060a1a140be816506ca154416c820a8d0b03b4131806d0b9e171c024808505b20e7c2a8820a8cff)) (q (ReplayFast.packedGroup 6 0x22c0b1437180ce0dc21b7c06706dd026e044809a8777023c1dd436d80ce0db21bac06706e90dce033837283ef01940fb41fb80ca07ea097c063025d049e03181268257018c095412d80c604b2092c06302490ee604783b8813b022404e40a1811202821dfc08f077d04a62ee81288db71db43b046d98eda1cf236bc76d0e191b363b686cc8dab1db439846d38ef21bea31cc7650c711b1e3b287108ceb1d9433a46b58eea45b2318c7750c611ace3ba86ee8d631b6c36346af8e561ca2355c72b0e391a8639587088d3f1cac37f469d8eb61d2234cc75b0e7d1a5e3ad86fc8d271d6c37646878eb61cca31ec77d0c7906fe3be81be8d0b1df43a146838efa1ce233fc6d90e2519f6390874e8cf71d3434946358eee18d233bc7770dbd16ee3b185ba8c7b1d742dd41bf8d2e06fa009c63d002518e631c80128c6b18d400946318c62004a0fcc0e100c207e2337c26b045d19b603289308cd703e4334c063236d199e26a913083d306140f4466580da467a32ec5f92291190604a911c844f025411346198bba186231dc06f21c918ce07790e28173024405c40b5812202d229bc5df0a6d08160368204841301b4104420780da081a105c06d041508be04a822e8453025411444498bc2112209fc06b027d02ce04880b2816f024405b45358bbe14d229ec5df0a7914e62ef85388a77177c29d444f8bc2113a225c5e10895111e2f08446889b1784226408580d2021230ac5dd0c29185e2ee861682d7024c0b5416f812605ba1c1c06f07050e160378384801b0eb40064613812a49d22dfc5f9224d163e18e90fc8b17013487c4545800234d2276c0011a5913a60008d28895f000469244a7800234821e3c0011a390ede0008d10876b0004686438780023422177c0011a010ba60008cf88567000467a42af800233f2140c0011a3109f613980d6843b146c19241f9a52a01d20f4c08b01ee05820d7c0e3243d059e2b786268253129c2fd86128187063c03282b1251502f60378386813f1c8436b400d801e174c2e3800d22ea1512006c00f04ca027c17b800d22f20a2c2cb8f0b23820acc007809f04ca0bdc00691790516165c8e08f0b017a04a2006c09f0186003405e800f2282099417e819f159a0bb402481a322d2459c04289ef0e2e470465981f107521c0a05ecdeb001e099404f80bc801b030c6f5800f04ca027c8a0861f02fa257400782fd03460032061c09f001e450406140bd85fa068c8a0800c813f003c13282e30c3e16fc2e985c7013e0b4c0cf82fb017a059c177917902fa0a2c0a4813b0c2e13e448881af001a376a0d7c96312be25840b8c57905f1059e05e809f02e2059c30f916a82e3003c2e385d305a6466c007819f04ca03b404880d682533b542bc812882cf027c061c1e91cd102f6176809f855a027c007826505fe0bec06480d1019a187c05f8297017a0124042814d02f60fdc05940bd801e0bfc30f817d124d027e05e800f04ca0bfc17d81a3019a4a943d3821d011e0b8c30f80c3045a0bbc93a817d0036059c0d7814d244619dc33d87750eca196c343809f1b9646bc8fe409f811e07e469e809f02e107e604780f902c647641d9817181ba02820b3c00119fa34048798d0519e203e401f80dd0136058c32d80d98eea1a0a061c00f04ca0bfc17d80c3034607a430f8dd31bf239dc2628153029a142473a817b09fa2562061c00103f102f6007826505fe0bec0d192a51b264bc406180bd176d030e00792a504ca0bfc17d81a31b264bc430f82ef02fa247a05ec7170d69003e0618ea9001e036406182ed02be174c2e3917505a211f418181711d3a059c05e929704f902f600780d901860bb40b8828100d2057c2e985c722ea0b4423e83030126187c30e8ae9076a059c94b80bd22a605bc06a80c9033a08140e08243016a06040a783c70c6637fa05ec28100d245d42e785c7005603f4102820902b2032c13880bd010905c6007828100d2030c8ba8171019202140d7924509d106be30f861d21da0f9a0b8c00f050201a406191750126187c8ce817101fa06040ac80e7076d030e06c800f02be0004157929704fa06bc9308d191d7a380c7408063030e053404780e51b0203d40a98ec101860674761864105d1030e007815f24c2380c06c8e8101ca3af404780011a320a040c38063252e09f403680930c3e46740c080e7010a43b41cf838909da3ae475d80c3061e1164775866e835f0364183800f22ea000430f85c70ba206bc6928e8d1c1e36dc0a680e502a63bbc257819d1de2142423c858e895f3bbc8ba8db71b0e03d40318e0f1ae2069c34887650cf6049c228845709f23bc20d7c0d9055e4a5c13e806d060e003c0d78281029a054c1e38063032612bc064819d010a0e2432086331ada384c70b80f508ae162a319c5c722ea174423c861f0a12064c31980e50c7519061f592ca8c77018c04791a08c673a44749858f88ae162627e8ba4895f003c06c8307252e09f40d783c70326018c140806d0126187c8ce8171030203cc0738085071213b425785890b17049c33e874d0dce43b41cf8e071c160c3c1b645899c26114422b84f91c2d13b603680d704e20e7c8ed44af801e0364183929704fa06bc1e3819300c6023c8d1806d001e0a0430f919d0302039c042809301b24a5c8ba85c70ba23a4427684af0d62499474944ed80da) (q (ReplayFast.packedGroup 6 0x451a707c7951c17024404981789c0f17ec30b4e038122024c0a281789bff17ec25586169bf709a40e482069bf3098c6f849cf80aa02d24e5c9dd139e0cc44e54df5839e07442ed4df18382081a1dfc3e906220dd476483be9bdb03c42064deb80ca06d43184de787da0c442a1837486e7150c1b94de3811e0fac35a4de181be03947864ddf84c208a26eed2210ecd376e2988dd1a1b6182a434c06b1ba1217e287852e90af217c42b833310d1217e19a832f10bd375e2d08dd38c921dba33fc67f0cb1374603784768e7b011439e4dcd812a09ac06b4dcb84223e126e3c26f040919ce1c8843300ee19cc088458780c6161a6e1c05b006136fe28f86010bb5029e1448573014e09126dbc24d036e087a0ccc199020604fa6dac469070936860c391e90259346668c84fe9b271aac3c2871b0d3a15e42b185af0c550a6607480b485270a6406582929b0f135c0578180903f142425d840a8a8315042fe881f1b26245c6c38a2a9b3f099417e4d93903e0b7c2a085fd1b262344182830904ca0bf4064819b033e05ec0bc815509ae012405a4d93903e0b7c2fc85411b2617f46c3830911d20a2c1418913116e082c2bf81f121ee40ba40fc54115ee367c40f8aea9b3f284c47f85fb15ce17e46c985e30b7a171c26f8db50c561e143578d9f0c4e15b46d08af29b6b16145784d9f89aa2b9424184fe903f150450988ff15ee17e46c985bd0b8e1344313856d1b6915062fd85e30216207c6cf8af70a8223fc5738af3023615fc5728dbf1b6e2baa6dfcd9709be1c046ddd0cf0c5536de40f8d9f15ee15046dacaf30afe23fc2f18b3b1b5313643a945419b3e2bdc40f810b0bfa17ec2f185bd0b8e23fc5098a7d15ce046c2b6829d15ca189c20984d115d22bac26d8d9709061c04867870b0c7a18ac2a084609b3f042c2fe85fb05be36a408d83050612099417e80c903462cec30d84bf081e0a2c50c8a1b143e367c5154da985be042c2fd8907122e36c44858d9f1b5224126d8c2df1b4936b616f8da9896e186a342c4cd0d09369625e861a9b4315fc3a94d9f8e0a0b8c1824d9b8a1a14aa6cbc413090610da382c4130e093606397852a96bf1abc3c247058906494421b87050f012cee25e882389a2142240fc5f9121e2bbc16f881f0bf217ec5978b5f0216178c08d830516420b8c20984370e02433c59d862e903f17e440f8823090236045a3890f15de134416f86849b2717f44878a2315de361e16f83050612099414482fd0336067c0bc815902aa02a425f8084967717ec5978b5f09ce2cea6c0cd8116ba12442458b21165e44bc4874d81890217ec59784831642360408d890e9b03172c22484d5121d35ee26684469af317f430a4d7581fa05aa6b8c5790c5935b62e386269ad3175429a4d65863a43fa342c50907a30c243bc830486c71a141e8435986b200741b14d5f8c92168a6adc0eb0169356602a83db062e0d6a6aad25b0e5e14a42da84349aa7104c92d84349a9f177c3134d4b8276180c23f4d498c060b426a2c34b1a8310842254d3d8696113a69dc421089134d61a8853a9a63180c09d82d08df3146c29a46858d0a1be2696d25b1a53137c39284fe9a4b180c09d849f08f134861a591149a3b1da430641678bbe059a68cc7250e4e496c3b584370b62183268ac11f0899344628e851b006134362488437021606023f0c2850fc1342608d84489a0b0a2c1834d018d2e1c6a67ec08f01120f3a67cc08f011a2d6267ac76b0e8d33c69448c8f8e321dac3064bcd880a035a5acc50f0acd2cc620a84ca959f09ac926400ba3fe002c0fb4acd811e0fb435a4aa58032078254bc09102f91d8e0d3876301352a5602a80b293ff015c0f249ef86de26a60cb8078933b00f403180dd013605b44c9c3790cb5262e2ef81e492bf13440c0495b809202ca498c2670b521652496c57307cd22be0c982b10249198e12a81b90cc5148e29185da9137134c44cc5e10c4d0c8626a862683eb0c8418f85da81870ac4061918f03e9225e0008626912b0c641ad488d873a0e1242ac415098d213e0da92c3231207d23fcc06b033e035a3eec077251a02723e7c26705211e9e27d84f28b5716ac313477d84b247fa3bdc56d048d1de613281a3248d09f60d1827c8eef126c21086ce8eeb0c341b6476d833e01ac13e4765835202743b1d21b0d1d1d8601a81f88ceb19d432f4711a46219d48f3871100ed1d7e26984488ebb00d403a475b805e07923a8d10103c91d3e88180128e9b03ac0bb83e301651d2618a835a8e8b00bc1ae47438bba189a39fc2730b311cf621981108e73049c8d481628e670ab49144731847e189a395c4d30c4d1ca68c4866c8e430d242b7911f0a691c7e1f186268e3b0614330c6610cf6069a384c09b0e12197a38bc0eb07c202d2389c31506bd198e04d8663043d1c460888485024d0c6e97d807886330c6c18c85da8e1b462c3354709a46201d2381c6af09fd0b5620a832f08690b3616685cd05a91bfe0fd86fda3f20dba37dc191232d1bce044920a8c87019c32146f180ce48e2377c089251d05b60c3816c8ddb01bc92346e9830e4b6a372c1871c751b8e044923a8dc3000487946df80ae078236ec0cb22b901e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c82c3022c0b041f580ca07d2051c0890145087e046821e82c7) (ReplayFast.packedGroup 6 0x1da492d8ed5071a120424f8edc9dab1e7476a87b89dbb10ec43a48618f3a1ee44308ed580d205447b1486188c20e240378023002a054468c844309821eec1af479d8f3a1ed423088a110ea124c77887b508c2228443a84931da621841c48023002a3b541af835b0bbe15bc3924ed5871a4262769c7b508c222843dc879d10ea124c76a81511da53b5603790a88f3b1ed43dc811b0f391ee62ac806905660e240638ef5071a0e3c76a8fb31f523ed42828edc894708443dc41bd8bf6128c89341bb837a06ec31e4ef98c123b9631e87668f6b13ec3da8ee51deb01a47904ee589f611847728ef49def1b0c35382169deb1ed40348f6302a21ed4778c0691ee53bbe28c85369dd7007c00a84d309ae0482774c5d50b9211ea42cc8591e993b9624a848f11063b8608d87a293df184431347b58f6a27ba76ec4090c221c924f7c0d100de13d485647b59dba1ed41c6838f13de054484c49ef871e0e243da8edd02a2031c20483dd0c223bec4f74edd8712031c2ac838d1daa3ea4204861107ba27ba2acc06f1f5915562ac85c90aa93b6e2698d3a9dab008c00a85e10bbe0d7c6c147b59f4601ac034815b0f6a0e24230806f0982110c68cd06f071a41ca3dac481093e3b4c1c6838910c2031c20784090f6a01b4816906f1d6608441ee85ab20a91ed623087c51a321ed2769c06f20e53b360448035013a197c32d923123ce1ad403a81ef02491eee2ff87ba9c0f17943154dbb8c8a0dd24f7c8610c4d222e01180150ad615a41ae41e9882a10d4380871503d21322430c0d100d213d42764675813a19d4088485d802200144f748538ad214d219dc33b0cee1942426c41322791fa614583088fcb15c43134723853a1fa2230c4610e461f94893484b841a083c7ac484781a213d23f6c2e305ad1fa62868d9b0bea460a3f2c0d10bf613da391c46121721c8c0358fda8e471c8c22c87bd80de42b23d9c06f00d601a47b88f2708b23da2391c72305be01ac230806f08ee211a391c4610e4601ac037847700da41ec8388fc32056116430b85f90bfa222c3f381f10f6d1c8e0688e0709ed1846063840f0ad61022230c48100de01b425f84b709561ef416f861105ba1ecc2308723109a15643f285751126221c2f888608fcb17dc037806d0ab215d4429886110951c8e037806d0fd21f9c3fb87ed0bde156427f85751b761c8a230c53f08c207c43f487e51d9a1f9a3dec4ab096e12fc2408d791cde21743de87ec90bb39bc06884ab09ee12fc2408ed510ba213441f85f506d63b4a42ec0d1095613dc76a84bf090218542fc885d06093b4e06884f700da224c443888b09fe1c8c867862b0a86410a42ec2e310ba3b6c1b588931da6221a76dc8ad1da6227a42ec8651da6217276ac06f20e13b4e2f1887b8e0618ba430c62b0e071c0c3c24859841a3d6a393c015004215bc2b981e68e4b0f74313446180da01a442c8861113e21ec44587ed082617dc27f87250e4e496c36b843508c20e347a64859908e3b4c42e88591d9b3b3427f4ed380de01b41b590389d9b104c39386d7227a20fa3f1c5710a791ef63f187e90fce3b343f247bb80de01b476747b380de01b43dc87b70f661ed420984ff0e4a1c9c92d86d7222644f419987bd0f763b3e28c85569d9b104c89e84ff0e161c8a395c56b0e553b2630181f48c87190c0fb4ec7861a0e2c1b64ec392a6122c4b24ec184ba07da75ecff504223fb275dc26f23891bde18b83c08cfb452c10243bb8776163433e86f6825f063407c812e8e73063407c87389d73039c04243fb87f6035a754c17d12be03f48a9471b8d3a1c6a752c06b00d2055a74ec4210c06176a74cc0bd07553a5e211835c8d9f12cc3674e938b6e0aaa748c3331d1b143c2944e89866214a2742ce850d0e14ac2d785b70c1644fc1554e858d861dbc15585b30c15364e26e8d930b6a16c4740c56322fe18aa73fc73f1e15364e26e8d93115139f61998d549cf705f40bd8051016922ae28c85348d3f1a7c39a48a989ba131a3f8c5770a26158a3f7c573015e09123e1c341069e00c2275c01909d51f0613a85a08f7f033c01382050f9a1e543b987bf0fe21f0c73b88aa8f7f1f343ca87730fde1efc06787c10b2a15dc84047ef8f9a1e543b980cf012e02543f7904720f21654454856121011fbe06787cd0f2a1dcc2ca80cf004e081473b90810aee1fba73bc1f1205939d608582aa9ce31c2c2314761830a1d82737c5f90c2939b62ea85368b7716ec735c6a1086939a62b486269ccb0ecc8624e63895211e271dc60b1abf357c3b74e2d8122005c04a802703ca091a705c091012a091412085711c3d1f7e25684468f2b024404a828b1c591dce16f88350fbe1f343ca8e3b03aa382c085829d05561ac43b98e549cc318941224e5d8122024c26a811b02fd39562f5860a9ca3133424c8d3a9c93143c2954e47819e033404b82fd001d390e1d984c69c83127471ec5fb224d38ee04880950126091c312817c9c6f009c0f04e339316091a716c56d0489388e12280cf018a0a5a710c2471c3f005c01381e49c37386c30546478c8e1e0270dc64d0ee5385e2c583089c2713742644e0f806a1f72701c091012613440be4819804a033409f87951c06383c0a188191c0e20d240cc795004a0334707810b027e44bc40587df0122024c2f5817d09a2205440c84150922)))) (q (q (ReplayFast.packedGroup 6 0xf741f183d70dd2002c44b8f8720ae0fa476641af86520e340b380010e4e0e240d786b30c221c741dc8ed70c4d1c761c480c708120f24207805f00160e3438e88971a323e1a44bc18701c203d42d48f91213a0fc4766471d871221e430888968d67061c070803701ea008c00a84fb0a0a12c472d871d06b60f243b286b30e223e6a38ec18701ea1c7272dc4fb030e038400083b90e3b4584388909a877321e438e41af830e0384194838d02ce00dc000872701ea0e2403681af0a0a12c41dc8efd0e22396c38e90329dfb13ec359c0e122c10ee6393850509f6061c0b380f5065201b41dc903322c21c421dcc7270a0a059c194838900da008c00a835b079203d47c290431e0e264c38841af81c200dc24080f5018e01b420483c9035e1ba41ea8f85207a07a6783867507d20c4432f865b23ce0364359871103d20ee2374c06d206906be063840900da0f8481a400b830e038407a81af0422093c327923106f246cc374836b06d2002a68cc08901c200dc02f8d1900ea3bf43c3c7870cf13bf60c380e1006e03d40b686e903de07b41b383690d11346607080370ca21e1e90d809a8e73131439c472782ce042c75241f3807a022407a81871e0e037432f865b23ce18e435a81f302491c7644580c707c2102439386268e23065422f812686530ca40378ffe88cb059c085806b00d20552194c329030e01ac0378fce865334640b380e1006e0e2406880c700de007c23284090c220f243888f1f1e423bf426984d707ba05ac3c387990e3a0ca4793865f1e0e3e52793c0e1006e01bc035805f246201d47e791e701ea05b40f686388e3b01bc7c78fe30e3a3c1a790c10b071201bc03585df0c4621e46d98ecb1aae060407a867506661e7a78fc0c707121844204806f07c63b9c77e471180de01b481c44659a32059c78f869108ca48c4070803700de01a4253838900da01ac7908fbb1c9e03d43888de1206d3c86070806f00d2129c085838900d64b0c79081571bc3141c6f04f2180de0054010898b1c61119668c8167006e1a3c90d810b00de01b4035806900be257c3c38157090212c425284bd0f321e6c3d184130bd218243b787670d261c2c1c98465065e0ca407a8f070c6a06ec7c14f1f89f6346478ec0e103513c6e04681b90c693c1e06e809c9e03180c16b47278046005426687269dbb00f406e86749ad317542264d1980d201bc7b543c389a60d446b4844c82cf059c1e18edd00d2346276ec3c300d23d8a6f0c627018e0f9476e840a8dcb01a402f86e525e6378406e8f108dcb093c372437587de034c03486eb06ea14fc2a185991eed3bd61c480c7081615a43dac3890f693bc626c80d100de01ac0348023003e17442e382e921f6454c23f845f0dc2221268cc1511e411ef66e9859e8dcb09547a7455980d601a479444cf85621b921e1c7bd0786133c2ac43c3878601bc68c4eeb8ede183a3dec38d0786059c0378d1902a23ea21e1c1670712031c0118015078611061ad84b108110f0e1e1816702a20e2422047b784ba1bca220c06905661102267c15102cd11061ee844089470bb431343c387120f0c03482ed0883222c43c862687870e240b38023002a11041ee835a82cf059c1c48023003e00541e184cf09a213341ad87b70242128a3dcc5e90c191ede00f8015024201bc03487b71e3a0e447d247b7871e0e2c78d43c380d601a41e18156894701bc0348f1f1f560e347d343c382ce0e240638eeb0811059e3dc816707863bd426c8869094601b403587bd20ce41043db8fd68f7b136443484a30712031c204806f00da01ac02f905d1f9a40dc3d480e3032a084412783d507c2427c7c98de3006a193c03a44a380de0e3c251888709fa3ffa251c38f00de01b4035845709123f042518fba8f6f117c10887b68f73059c26c88691e023bc43dc806f00d601a43de4f0589d2189a780cef502cd3bf60378069094e189a77ac4d90a113b466e992668f7b3c94798845709fa221a3dcc06908aa221c27e8f3687870f0c0b347a9a11e0e4485443c3871201bc1e188790f521e762228edf07223b2a222c38d071e42621e1c86109b20e2431385090c21059e1c487b90f3a059c1e187bd071a0e3c76884450a06425a768c3c30f7a059c1c4838d071e3bd443c8ed09deb0e3c1c680010712189c44590988f7b059c03790a907860e443ce87bd0a0600041c4806f211e3b9c313888b818e0f7c445840a909f083c42748679bba499a222c023002a1114393c4cf06b50f0e3ce816710ce1c9c7788ef507860e2443c80c70816222c87a4ef580de01a476aced51ed53b7600a8d5b1da715b431347278f3a059c4338ed30e4e1ea603780691a4e347c1c58d1a8e4f01a47b9872707f20f0c76e90f500d201bc79d806d1e8e034c0638573052a3d5410687a89dbb01a476ac38b1ecd1c9e1e1801500421c9c4c590f49da71e740b3886707860e241ef887921e90f0e068806f00d617442e383c2913f01a443083b690f3008c00a85e10bbe0d7a433c0691ee9059e3ce87b900d2059c28281511ec121860368069004643ec42bc00d095d1ed642b8867066221e20b3c79d0f72059c1c6806f0a0a1ed20b3c79d0f7214140b347b582a241c20b3c3890a0e12c40b3815120d9059e0008023002a0d7c0b3835a8f3b1ed423088a11da61e742408861113e0dac2f388870c12) (ReplayFast.packedGroup 6 0xdd27e0c0f105210dd6191831706e93ed602980b29f6703ac0594c8f991e0f027d6c1db1b353eae16c83029f4f15d42d64fa583b622e27cdc33522213e4e2ff85509f1f10540b34f8789ce131a7c2c4df18fd345626983531a2920fe005883e9f07066c17d4f7581de02127b4c415015e34362488d0d0c1d3d9614e82aa9eb704ec42e4f5989ae1d0a7abc32321f5343626b876924b634320b3c5130bce059a7a3c6a10e69323e1918f4683a307440e185368f33179c3cc87f0915317942488c8f11511dae3b587809eab12442498c00980712442498c029ea317542e484749e9f0d244554f47862e14d27a2c3270a753cd63b4860a910f221c3a34f178a323c5a799d17d1e631d542cf4f2d85be1852793c5ed0afe18aa790c50f10dd3c7e6cd85a1041a151a02ec08100b931b66368c729e3703c414b4f178bf21542636c57f18d930362bc858518193c562bc858519893c4e2bc858518dd3c4626e84df18852f86245849517c122a620a88a89e1f10a42ed4c8d89ce3232786c4dd10cd3c1e02d81e49dfb12fc8934ef58a1e08aa778c2e102a93b9600e81e48c97192c21d40d38042034c1174ddd85120922608c57718e118366ee860c8dcb1b946084ecd869214ea760c3551d77077c29d476b8ed6499a6d0c0631b413ae616c82cc9d53179486e4e9d82b20e9c0aa4e5b84da16b25fbc48f0922120c5fb4e3384da165a6f0c2e11d550eee1f683ba9b5f1344754419187de064202fc0dd00bd364e3108e328187096c0614d2b807e02723d4c0651e35111622287a89a3315e46c94d0f8bc23a721b9c3f106e533d601e809a8fbf095c93f46f184b21bc2377c0350ddd1e8626687de8397072c3d04c0b807a3c1a4f7c19f1d7505b6031816c8dc7036c37146dd81d21b7244fc16f005a467487d819b001d1cce01080d3045e007c0689153238e01ac03482e9055e03e403784a7004643ec25783e9113e01b41c3824f1de213b427c8451031a003c5e9873305f918de0ce86369393012475c495b85be37fa3a6c0510e99190e2a18642912f046c22648878ed6182a43ac1c1040921be0ed852a90c3126c223485d895211da3ddc26304151ed639786a48f4700ac00c81e48f430aec104479f838208223ccccf50c191e2e2d18dd30c1d1e268c580768f0b0c341b8464390ba190a3b2c1a309e91d8e83c90810ac2411a393c4cd08911c962f985e90bde339a36ac6030c020e0a355c7190d561b543c2852b0b5e18ba384c6e5181e15dc60a46e58afe15e460546458c0214642a84641866a0ccc4e44441806a110231bc10722a51846073895a8ab3235c46f833511b1141e290803089e70c5487e446583921902220c0db0e110ee645a81db11bd0da6148856d052d0ca62688ed283e715fc31687810d9a1b6415a85b70a8d06ee13182068323022c03384550322191476341af835e21d4245886e835f1244243888682cf3b9430540c78a863b02005c06b0652002c0638559071e3f5a063c1bb00160ca41c48167071a06bc06381f300d601a417489ee83e701ac1ee8fca818f0e24063840883d3135c0c041bb80160ca41c48167071a06bc283806b00d20ba4313888b1f9506be03588791b5d059e00585588183134c22640898b8616f423f405f807a1d92005c72702ce1194194800b037618440f98389064e06bc1e4803d090203d4036806900be3cb47a480dd03d1017e034805f1e6e00f404480f5030e03740608f0683e718dc07a838901a201b403483b91e2a3c34787808f07d207cc788824f07c6114422f8f1706cf141427941f3871206bc1ee88790b561102060c65f2436479c1b4812701820d9c0f941bb8c2206ea359c47f0981184601190fa83770ca4393800b0e4a1acc0b380f501a601b4034805f004206ec7998f491eca3d5c0c3830d008a03941278369243618d478d81b51ea23cf4114823501363c521f1c18701ca161a1bac1e10a7506ee194831107d2119431b872700161c9435981670712031c1f18375081218441e483e70f6a135c26980450f3210c4199879f0f1206ec255846108be1e6a0ddc18700161c9c240816701ea0e24036806900be13043d184510f76183c09387a10ece19e42f3921b0c6a3c1c0dd8f0e86eb18dc39280690a0e14142588375030e065479a43758ec6189c069806900421e2c1e4892d07f208a479b806d00d23d3418883e900d2017c0f986e51e2e117c1ba47b580da01a402f8f451e5e07cc789478b80d23bd47b3476380d218842ef8d1b07ce1ed21f1c3e901ea0e24036806907c614146f08d2b19fe341c687819508be0394127858687c70e2406384090c220f8c3b1478980d23cda3b1c0691a5e189a31bc0d301a218dc007472580d2008c047872521f612ba392c725011e01a43b183e307b20f9469186268ec70e24063806908121e242588de10f160cbc68d4725811201a478c43698cf24a641b481268d67002c39386b306511c7601e86e981ba1d8a359c389018e01bc03680691a5e11042d485551eee1acc283840909ae1e842a18f4c8d6701a4697844110c216aa220c389018e102c20786b30a0e15cc22046b381a6031c14a444190c2189a1ebc5071a9d002e0058329071a1c9c7fd8001071221e44458725035f031c01180150881002e194838d02ce1c9c07a8389018e017c0708187035e141c204840f0792)) (q (ReplayFast.packedGroup 6 0xa02159c4a713920acc26b924b24a10ace94d80530ad216742ef8627078e0bb41da82b3008a495c0f080af0516358c1db800f095e0934948830f070e05ec5e9919104fe03cc3d486b6a4af05ec92ac02f00564644929d0fb001d49460298d5a912f431c44b52398ba2189a900c32f07a53c4606484f8990f04ec8a28d49114709bc10346f982e6057234dc1130211129e6438053094e228c2b481e10a3a14d2253c8a321e627242b485df015e1be491c84d11892173c29d83c1046a08e478884af001e0ed41db854505ee002412690ff0ac20ab41c384a703721bc434d821e990f228c8d44c57a402321c62b46f9914615a437c519f95ca2b845758ae915e2467c57148a380aa272404885690bbe228c777925109a21c5c05281dd04721cc437d85ad0e660d142c8803101ae045c91746fb9ab2015404885690bbe02bc052823504721cc41ad910f0b5a1ccc257800f076a46441db8315011e1db413e82af17a6093425382e909da0bbc1f486faa4a348e438b524f8c02296c2ed524b814a1022924cb4d09be2cd2923c03700ed48ee3018f0e9147228c38b4a6b948a12445204a5b853e48ea38bc0550e2d29265248a6b091e296a920d0ff08f53c467888626a47f04cc0ab518f8196166a533ca6d14ce136c53148a39146463c6ac523da17a421c31490b8a4770a84018523584e2081a451c5df0ad2228c11c9235247302940578408a46b31242d68f11a2a2003a628cf1118a148be0b4817a95430d6c28d85369147015405788a2953f2a842c28a9e914715a42ef85370b9e146c190835a913b228c44e84db112548b6170907ca4573d8c82a82112059489630184290542176a603c4d5218e00c408b8448980b48946038c049e031d9427a84f103423c02913c13702ad45163019144859b04ec1664d4b9a9613025e2c49115052dfe5f78b7f173e123c5e24bef97de124c2488b74a44b306463e848f19a1301e2498491180d488e2498afc98a331142738c509657104c595522189a21d0a080c0ff0202176a562c5e5158924b626b892ca43f454c0bc51f58bfa47d290ec4df1019486606b80a51b5d485e2f38c9c8ed71dac7034c4989a2189a011c015004601a4037836107552fce6248493090e2fca624cbe7091a312290acb6f091a2e4a908c5ff0aa5483e2878e888acf086c1d68566a41b0c541c1520b8a1e158a231c5ef08c5321620a8413190912861bd84a10755481e2f590aca40b10542098ba29baf15e46eb913a97bf0cd45ef4f318e5e3cc242fc85f25012b162f785f11589480e2fc8fe297bf0ccc5ef5201882a106c62651fd8916311a345c25f01ee1a2a3f6d12106111c2e2ff85db0a0f147c28344638e16433c20d84e708c618bc09187eca31b1dac8c6460d8bca1832775ceeb0a5539c6738876699e3122c67851f9864e45fa775c6871dd53be62f58ef8a1b7182486d8e4890bf3d1c42f4f8787663e1a8e3c0ab03d13c5678a91c7199d26360ed898c8db70a742fb86daa3ef120c7cd514789ae451a8fac2dd0c2947ce26e84df190947c608d84b70891159628785648f6b1ed410c51ef8a2617d42bb91ed83e2151a8f5c14302f547a61a3917e8e371c6c2b151e587660f328f1c1f50179478627a84788cfb09c433e4cf18bd233c2443c5e7110e1fc28eec42706ee0c928edc4270bb547662bc9170a3af123c6969112a3a744cc94051d1897e462a8e7c7c30a69472e1d987f0a3930d3c29c51c78aee331a8e2c1c10aad47062bc85f10c55450e19791129ba745b46e99142a36f14648db51bf82be05ea8d2c5ff23493e4e7c991bd84e208128ddc1b70c721ab493f51b98a3214e28dbc37b1f2546be14e82b6a35715a477751a98ad214f28d2c37b0aad467e20a83b3091e0cbc8cf51a1807a062c374519f886a0f3434b87069a0334041e6519d82763c028cdc5790b3d384e00d802f06b522a61d988a898c710547094c0598c612545f641f38be207ca5fbc29d0bd60ad25f7cb97092a2dba5f1c9c902a92f865f18bf717c2466a5f1cbe317de30125f1cc4518c212345f14bef890e124c5f74c93a1fa1552602cc05090a324a8cdcc4d09122faa56dc5e50bd6179c56d426184c203a414a51978302039c0ab51958a3a074a8c3d0fb07cd06a6075840e822304448c381a89cd3177c73451938ade14d28c7c3510ded46362bc8e069a330ecc68c518b85be186a8aac4d522a946163de913aa2ff135408d84b5089d45ee08d8180887b172c21e9126a2ef057c86a51719bae499a8b6c57f0b3d45ae87e85569e9f15bc7a751698ade0d4429a516389ce18aa265c15f09953e1e20d8f86a2ab12dc8aa4add8bca17ac56e515d82163a128aac11b089d451e2b587429f0b13747c2514183b6263a89fc2630b5944f630085210bb5265e0ed8996a23b139c26e8c92a22b135444b510989ce322a883d0db0c1143ce2b488aaa1db17fc2ed50e5896a11221bac56906e9438e88c913aa15b37447464e6b86663a4439ace6b0e69321e2098c86a13f016c1af509b8b0a17b43154ef9853a3be284bc3351aa941ee2de85c10aa141760ed8998a0af006c3324f2d8bf23cb2821c4df0c5540f63418766a06b14342f390dca0670a742fa863ca05f1abc815c4df09fd3fb62ff837b08e93f8e25c91269f9b179c30540b980a602e27e1c4870922322a1bac02f003a) (q (ReplayFast.packedGroup 6 0x122c036903f00d63f5403790a708ba1f14068801f023605ac7f2818d01f219ac33c91b102c106be3fd85e310d2155440b848b0b9612040d7879b10c7135468442b180da01ac81f82b11fa9178e43188170aaa178c88d486589aa046c872486390d2216a3f3c11b0f351f1630682b11ce21ee2317c0e1034e48cc03b455590d21f143f38891102e228445987f70e06178c037806d00d618bc31582e30aea155475c86048fcf21a440b87e708c1216e40b921d11391f9e8e887c78016216a3e2c869102e01bc036806b00161f1423085fd0bf21f9c42d84b310ca137c43188ad0f8e07c47dd8fbc90cb224c26e888490c701bc03684df08be115c45687c703e240da42dc85b09be21923e2c7c50016218c434881701a201bc0348015004212d41d5834b114e07940ed84f70fee407a93dc34b10a51fde45984df11211f9e3f384df0fed21a6068927b09ea21a293dc00b095220023e0c6490f8149e6036806b24eb175c2e482d29f7711547dd52738e5e45f46cd85658aca075410d8242a4e315b414585ac9e3f44ec6a987688f0314343bf87810f061cbc36c86491e3d47c62b4834b1155228622881af1106120c4504ec18a9a48d2496c0af125934d626a91f09a5715cc7604cf58ade34d206fc0df1a55266e06e8cf4894715c4251425f84be266a8efc06323bd19d601e8674a4cb061c140526180ea00140fb524b85120a0c06b52418e5e14c291dc05906b51c9e25887269eab12c42844c5d9eaa2f9c24a8c5c9bbb02946ee52158122025c1f35181888a3dca8bdc13d248144c609e82d2a0ab296c91d4e5d82660b4a073c0e70169324e28d83450a6930666528c19090a31f2550caa10a79225e2eb85c905a10bee0d182fa907f18042ab43af884a454a0e7c4d522f5058e1d7883f2302058c649921503ba073c72e81df09aa225a7c1c3c1001d324e0e784d502c6324c00f80d122a605f2649d181039e39742b4816309aa0d1425183570062045c0c044a38a3a077429b41d183a208ba0e7d18102c615a40e790f31dde14640ee91310686128c1228f05252e324a782c591045d128e0e790f32262058c2ef84d7094e16aa0e7d18102c644c40e7892d1eae214a0e7d13107f215a48989157039e135c2ef84c117c23c120e7d1312302058c2b481cf125a3d5c29a41cfa262073c8c081dd02c615a42518245045e032c1c080d31bf602540ef84d7075e0d0c87f8031085249948168f8d20aa49847b144a3a262135c2b485df094614d42e785aa8947058c1d791812262073c2ef856903be0d0c6fc858b050a135c25182e102fa3e0c925809300de296a925cf830bb249920e7c4d723020ebc0b185690bbe091c12492151bf60a341428355010a47540e78f83094544c60b185690bbe492c8988c4912be05f4089919124d3358c0074f8385c23e0c0be526585c2180c09d847b02a20602930c2110881492e268918102c615a493081dd249648448c05261a302058c2b491d524bb147438b5257884e0c92925c245045e485e06584089f073e0c8ce52158ad2091c124853b050a147411751db8c06476a1d8c1130761484614684088e4b1c9490b51d5848e0924142822ea33f4854243849316e146660428156a31f47541db5181875e284a787c5ff1e1d0f1e04b83c6a2630ebc8cf5063876e4754007503b818a033c14843bb862215842a183ba992748446494f6da4f205f21bac375078135668c78408954b0b8c17c482781aa46623e7c4d705651ea68c787ce8e2f15a429b43af82c615a41d784d102fa060438b86a91a090ebe0b185690bbe0ebc26a8627104e15a426a87178bbe189c2e784a70f5214ea1d7c1630ad2177c1d787170c4e1ea4413c28b235a0c1a3d4c17d0302495436f471782c61c5c2b4828b048a0c1c13587e909ae0b6437d82fc8e2f135c1d785690e2e04640f0802f0a3a0d6c29a471789ae0ebc0b181790dba454c37dc0c908111b760158aa48d6f40ec7b6821120c518b62f2913b0ece433c7d3862c89d3016c29a43af82c615a42ef83af0c4e173c29d84a78e6605f40c0809324aa03f43548059001e0f1e18b8030876b0f0428d83170a750ebe1d785691dde463c26b8408875f135c2b485ad056703c4204428181ea049a13fc28b0491058e25389c90ad2177c0b184d50c4e173c13f853b1a6a01546b1800f0502135417f83b723aa06b492a913085031fa436e80b484ff129c2ef856902c6135431389c9050209fc15984a70bbe15a426a86270b9e171c2e882ff2522046c2b4844d1ca20d148b591510b590ace02987e9061207840e0918110ad0a062ef856902c61354313913100a6174426a817324aa11340f08351249509fe2ef856909aa189c8c0800e82c7129c2b4828102c6135c8d48055154106b614582430cde0c1a0b1c5691dde2724048859d0bbe189c2e7873305da14ec6ac800f05fe0edc1778bd3056605ec1578143030a0ba407c83af09f606b4347869523621af40b186e123aa0294121827f04fa37ec41343af8b8e17440a884e917c243bc23d42b39ab2003c8c8910f015e4752140c9c90ad2177c14084d118920acc2e785348503014c4e482810566135c1ad802f24960782159c6fb0e2d0a0694d84a7139215a42ef90f3056605dc0b9862705da0ed42e385d1055e0b640a891eb0f3e13a4174838717c20ebc8f084790346) (ReplayFast.packedGroup 6 0x182c3b39135056e0b8c15482ad02ba055c31185bd0bc2170c6228475128531162ee815d055a0b841838157103201ac0d08ab98bbe492c0f18e38892f125c240810b0222055c035812302ba17742f092af188a04e409d82e110324acc6308ab90bd60a7470d82b705c60c1c9258a528c8f0b8c3234c458bc23114959ce1909fa3c0a957c481021604440ab815d0c46178423992af128706648f58942a55f178433fc2d91725125e24b85e1163919d618382e0892f1204085811102ae188c28484fb08e6044470c8d2f1dce00dc070838f00ee19fc24b437181c201da088c1110866455c76b41119c3204441b88675189b051c7594675989a12042de85c308f60e7c4e48d611b820374077840901ea0f2433a4c4d8bbe17844ec81db188d0dc670c8e39090216f42e1870f07123acc0a38dc124ca19e434086770dd6455c1cf8ed71dce11ec1868c4d06e11c3e2ef804d03ca070c0f186211392162c122411189f64abc70c80ef0e1e0e044e480851c4e350c019814701ba04446cc52af89f6010c70c870f13923acc6b0814701ba04446e0470f8712125c759870f028e0de49328dc0a55b177c2f08c5b03b6276a955c5e50fce3cd2954c3d901d6102a8c1d1830a5107de0da824f03ed4a9e0c5805e832f065c03d52a587b60d82951c0eb07c22a52944c3971dad25be2ef85dd251225ba950c50d20654a762ef85dd12dd254e2ef8952a533188c27785089c1317744aa43bb9c1238746fb8df307763832524c5dd0bc2292294ac6230bbe1784310801700520244062835f230e1022947c5df0bc21c4a945d27f0c46142427790d2a513177c2f089450922259293fc5bd0b8601ac037847aa43b0e7c4e451ed878a154a626c5dd0bc210cc022830d067a31344ec850d0bce08aa771c45908ae3b8a8d8c5f523d9264e4c987bb0b5945c62bb859ea2db09d42b243218bc20c828b0c101006135566aa8d1c8e8b006c3a251258ae2092282ac5710a6d409e2698351088d3d0682a803090b3404442c8f40a023409c108820f2021409e8068213204d3c96030806300ce3c9288cc20d1e9943960e089fea0cb16ac1099064a07f108481bc603027611ea703c4dd1c0d40762f484db22353d0e258844e822303d40c38110910b135444240e78092039a79ec1db13053cee9298317001d34962108d249d233a4424991069ca3394426684991e7301642234f29a222104c8924e438836390a791c56f0a793c4626a844c90c310844304de78c4605ea321c3f10c852f3622c9264867700ec18783cb0676283e06d8078911709b4117477389a6113a363c1db141d16ae01c903e8b4b00e403b41e784e6165a001d157000613342f080bf0c4d000e00186c721ce13ec06e81b10d1e486c34891fb0b56429c8ab81e6858700a41ae41e7899a110c28485e10c3a40dc18381a30612222c1ef843f00b20b0c2b485a50ada0d740178029005a2f3413784f908a2079c3b98de685870f7c20580cb03463c4417e82c308f5000e00180dd09f606c4347921b0ee700d404d4003a14e110c2d591570006056c093c2d90ee5000e85386c709f603740d8868f24361a448f385ab087e455c2f0811509e6037409381870005049e18a806f00b200c488282e922023ce4791400388a2049c001809a93df03e409346c789f603740d886910d8e48c42d590a70886455c2158389072e3f547948f73203a3daa44cc4cd113116ae85380dd22ae13ec0d886912462050c4f785aa9bcf3ce46f38f3c9e7300fc04d4de79e723d0c6f38f3a8b5713342f0862706120f7c2d583891faa3d8a4f7d0e7001e27bc0a188570611429e8ab8fbaa0cb4af413d503f842601d281bc62707be16ae2d5901f81e2102a80ec459092d400e1cb84f29fcb0c441f4836e9fab00d403b4fbd8192102a7ddce51099a12c40ae850902ae112416c81a1020a04fa7cbc0191f2d05ae0ce816a83cf016c018834503cd3e5e016835c9e67061c8b081249e3f01340f281e11dc315c429a4ec7834213d24b3c8f5118a07c44b34269839209a41024eb981da098c14b431d863a02f2738c0f1073e0212684c3f309fd2a96031806505711d3e2b682428c570ae415a80630e9d16062c084e30c55264e138820a916709d42d148ad8276056a0f3c05b03cd228610081e0913b04d423d42b5856a0ae40c98126912715e470391c115a922462bc8f311c912216863844691070bcc18047838d321e0a434c42908f5216e933869d8ede19248b645658a1e1a1c34e85650a5520de2bc8aa5060e09d48b848179e66158a406c4871e3d1fde2a190728fcf1cbc92d8531055210e2323c5f10c8e44da3e3c30f008e004a163d14b0411072e0e580bd23c600bc16382088f8b065422b82808f730fbc76347b381de01a40d180d68f370fa4188836c8f130e441e587dc8ce713f40c58f1c8c5f00dc33945e39816264c0b64555875203bc282840888c30624317445d81c601e2158c34b0ae222aa12dc0e102da00dc3c440d181a2096c4068481102e1ee441b84df0902446212dc25b08c220c212dc0d1102e1fdc25f87c681a33a9441b810b01a213dc40b806d00d60054010845d101a137c3d98461114240fc7ea800b200603842aa82b104b6133c4279065203a078411c86ef1f2d155626f860d0e0a220a22ec7e710b6034427b845d08c23b8222ec5ef102e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38e493581c1131600cc02b80770ca2486c6b0899b1b1900860108df91c710086061870f0b520a141458e3924d608c46c9812501fa008400a898a824b43fc76b84011e12397c73c8ee7055a0c341f886f10a861bf207ec5a9018638e4118828b050a49ac6c9806107ee0f0407d81831dae3c246b08ef31cbe00ec1e583ed0f6d030e2ef80c301623c1c71c40b18bbe178400d80b081f7177c146856d0fc239640488e2081871c3c2b683c907ee0f8495782311c1e350a009c5df0f4638e401680190bbe178418780130da23b5c14585dd01860b84156812501fa03ec009825f0516177406182e1055a04940a880fd01f6004c6f2870f1b721c342d2425f8722169432783791b8219ac6f440c39dbe049407d8da701fa37642ef87a31c4e004c01582850186068c7578dfd01c213ac74f8de104be193c0da83791c8a19ac156866489d700b400c85df0bc20c3e27583f706bd097e009812501f6177c3d18e2701fa37646fe80e11b4e022c01c806101e6378432783790c621c441878ea322163a9a061cda70b7a17141688e9b040a391410781b50185049600980710bbe1e8c07985dd05163b7c0c1813102aa0b84156825f1ade36646f78037024a03846ded1030caa36ae387807684bf3b7c2e285c3026204240cd828b0bba004c038815505c20ab40ce80f30b521c3c12f864f0b4a1b460708e1884bf060c3688379024a37146d5825f1b793b7e00f80250fc1378638785a49b6717746f04d4b892e040a660cd9908b238c224bc5df0bba125c95684871982076c4fc44978bbe17742f084830916125a009c28d1a5e0a2c142801290f3116422a8dbc86ff36cc76f8d851dc6040a009c019010a177c00f8025005617042de85e10b520e7c1bf855101ae081c0c181311dae177c3d180f31c7217042de8551008e10047848dc11dce397c1568063024a0c340da85432206208400947c78bba0b84689470f8e1e3b5c2e087c70b7a16a42a8828b08020e242ef85e1051a15b443c835922ae0f841fc9295255e025472c8137071216f42e285dd0bc2170c16b87791a964a2a957c5df0bc2091c6c9909ea52b37ec6fc8246a51734bc773838f1df547562e285dd0bc2170c2608d4b252a1de469847c78e1e0e24142856d1dae4a3c8ea801b00b608bc123470f85161c3c0308391071a3bec7738401055a3acc0a581511b82363470c80f502da26748818d61046608e473c8e39255602340db87c71de51bb6237813721fa00a4376470f871217042de85c5051615b469784010b521c3c4e4928b0aa2091c7738dfb07163bec0a9814905a54aae1ec910c880317742004d93805e00746c9529d8c4615b488583e6a51b0724117528b87120a34142856d0e1e2724042804b048e005c00e928a8147021400e90fd08a200cc02589c902a6129420483c91afa4a3432f80a31aa14a368f382811b4d4a2e4e485c10b7a35846c685a90dda43fc87e81390aa6370413482ad133a38628f5c1531d65475602a928e9f13405c816820f1ec53af625e91269b973e246e58f1882c33af479b40d981f2196c06c8160a28303b4883c04f0109437e25e84ab09e11c6e00b80270e353bde1cb85349c5b15b47164ec185c62fda43bc0cf018a024404a8297048921ce439848709222222439c873091621da75dc413090e10da715c56f09a60d4490a4e1b869621823bdc091012a1dea38dc1e12355131e1d9871b098d382670581e09bcf17e477e4d698ae6437a6a7c5cd0bae1542630c36923aa0a42622c44306bd2b5606785bf0b351d1e77b82aa8e8715b43a146db88360ecc36d87470ac52b4626983511ad233d2069c2470492034c72c4ab9a20e3a32534c11b1b0d25ae14183fa92a715c46a749438ae20d5c75d491d848e03a405948cb8a3a077467a48c5866a3a32371d28d0dc523063ca87cc8eb707047604647804e025400b80911b261f3224bcc6903b6278a230c97103b62332200c2e11d65044602d875b06bd040e240810b0222055c0ae891d0802040c6f3442fa28229a2081c199020646444a14401923a10bc240810b0222055c40c85dd02ba0b8424b806b0c462304230864709262314284894309b211cc17182ff10ce100449d48c5919625bc0ed88c48c8f1774323929c9197177427d849112de191e0ed88ca88c31774230849112291186240810b02ae0574230829d0bba048c311896b0a12250c26c864712fd1186240810b02ae04e414e85dd02ba0b8440c810f00d6048c2ef84930bd6386c15b82e3060e118492581e29183247421784970866230470489530bd6076c6ed491d82161204088815d02ae04ec16c891d02161204088815d05b2055c09d849708660aa4311818101322ae41f08ed69573177c5d38b850d3f0f4c34f8530885f125c240810b0222055c0ae8623085e06648f588f0928717741708307027204d440c806b0c46177c9258ab922a647ac1dc467f8472078a230cd031bde1184715442f8bba10bc2488a90885f042c2408157021e188c217850908e638646978ee701c20e3c321c077246606c2200c6230a120e24200928b04fa092c1378e191a5e3b9c72f8f091d2a03841088642885f10bc21985df0bba2b4456a92ab15ad125e240810b0222055c0ae84970cfe1784541467f8bc204ec33f4497892e17742f08b26892f0a74240810b0222055c24b81230bd6) (ReplayFast.packedGroup 6 0x1bf236cc7570db246c21b2c36508f529ee24590da93a313540c049cd83c607942b6929e939744ac17047ed84e6272c0d1817d139a27440f380930fda0b6417e49d1939a01bc03681a304e60bf416c9279107e45424e6c27305f5272e26887648b4f169c31349a98bae0a8414f87c310a5138e24a84e321c526761a48f228c83190443c89d092df07d487e48799396190419789cc8c8319044e5467385b20c121b8c3910ce648cc1b8484f93521e6a3efc0610422093c8b747dd80a23eca3e3c0510165059625481648f6f492466847b59a2214e23d9c72f0d823a4c2954773a08a40841078f768e1f12fc2fe86168e1b182c93e82168dfb0cd429446f386a60302378c51923911bb61bd8ece8da315cc12446ad89b6328a351cc8109be32a2336ccad23e632f2335c5cb0bb20b42331c56d0ae6102a31ac1e71e1516ae1d98d011c851696078840e8b2b127c69d44eb868e1dca236c34b0896175442944678ae214ea1edc2b708ae44da1dec327075a24b21ddc4871f350dfe2de8d6c81571354055835307cd0b3e2eb85c9059d0dce1ed86f6840b032c1024367891612445c94325a296081a0fdc0ef03f50a362a5854f0bb501ee108845c800f1a8c8d986eb0c9e0dbc003807a84af038c2d5423183460d9a111c19f027d087e138859483f70e7c27541cd80d2088a0d9c08d04ae47fa0d0d18903f5064618c8dc282db415c0424137814a060207ec44910c635d207dcbbd09222e62051c46d08ce176a021ca7b14da124452e403d94b63522011c60308f1008601781cd0e2e0d82009c021002633fc00985dd0516008c1708dfc8047008c03480130b7a171401e8153028e35ac7088d950322040c22b82d71c2a068c07d403d802637f2011c013029a37f2009c28b00260ab42004013802600f401085c10b7a0a1414585a90046010c2a8820b02920b14689404388de0e7409b86ed0f8d008e009803d00420a140118043014639c469740a38b7a171400d820505a2054c697404380da03ec0c1839d00420a34142828b0086006c10282bf01460e7400e90fd051a0554252805100b24a7420440439ce21f1c15f8d12804716a4009803d004217042de85c5051a0a142b685511bf24a546fd82070416006c0d9802305a203f41ff80851a5d008e0a9815119ee347c7928d031a1633cc021808d01ea05b433c8635061a0c4468d80231a4503f603682bf23aa0ea468940139d6600f401080130bbe177414582e1058a0afc0d08cf702ae345c8728d03043e178411980fd1a1605cc0db86d119f5087e2b69297048d06860a68d8d029a1774145803d05c20afc16281911b720eec75f806301ea05b41198239139219e47398e35242602340db8257043e010c31a830b0b520fdc1e08eff0ac23bb20c8c28b0bba0b8416285c10b7a15b408184510b5204dc2a88df9252a27241ff8d4b198104de31d801d1ce104b62ef83bc807b008401e8d07025a395c722814d028e35cc6ce8103133a11646a3921d1c9d04b60a98e44807b04b401e806b051600843e3813701f500f60968141028e35f4096828b028205240c8814700420a1401e8eaa832301ac3118509034203ea01ec62304ea352c713926b046206046a88e6701ba266c01e866312de197c91b866d0f6a3922096c325025a06441b981531b4e26740a781531af90dce0a98d50832304b4192828b032216f42e28db3077605341694191825a455c2d485bd0b4a01a419285c5050a0a2c07d80cd06e6100416b87b303360dfc43c81910206037469b419190f2040c6c88d831b16359c12e819086e716f42e2814d05a61002096c5a5064a00842de85c505161f1c67b8d1f19de0b4c0c3899d19e605446938459025a1a0437585a90e1e0dcc69945a5804234bc2de85c1051a16a41cf855309d7021400e90fe877735746dc899d1b110c961928021243a34ba192c5c10b8a08e411981d3004234bc04880130b82170c03480491392455c01883f71ac60c92010c4eb01c23acc14585dd05c21ab416082bf055a0eec119802100261c3c2d2864f06f246cc335820f0cda39e2335c5e11b3a05b43358d731b9e05cc07e44eb9d660a2c2ee82e10d5a0afc15683bb0466008401c8df71be6083c33691b30c9e13aa356ce191d661ab40a58dc11d661ab40a88d8d01c2008414585dd1d660b8415680391b7a05b2356c3bb046639e41dd80710bba0a2c759802104660b8437886f302ae178400980fd02e60ab40db86fd01c21ab237ece011b2a1b446e446ad8d5a3b12368c6d10cd51ab601081b700721f7c35692311b551bce1568143058a35ac6bb8d7f1ae6038412b884e8de30a2c2ee8eb305c201c40858157244e01ac07d46d18cf2484c3ef44eb8e1e01ea1ddc70f0dde3582187cf091dce150c72f425f88b2040a092c05b06c103f60288120804701542ef85e100450086142828b0042038406d8def24d634fa061c0590241008e18b92a4804301842e085bd050a0a2c2ce85a90e1e030c0108def1c0a38749358231007634fc6c98df704b2008c70880fd07ee0e741e085511c1a37e41e583ba81fb00ec07e83c90fb9008e2d48e1d04b234fc702870f0bba17841458481004603f41fc8b7e81fb0f0470683cb0ac22f72011c5a91c3a177c2f083f70782008c07d8e0d03060fb41e586f280431c3c2d485c10b7a0a1414580210aa6)) (q (ReplayFast.packedGroup 6 0x4ae0b689c9021209a4095807f21fa090415d82050066012c7c683c7029211a47e28ff720fe065437443c79f4641bc6a0907d086628ba15dc01b1ee90a36004925280ff054c7ba801b234e01fc0b685bf0ce901fe1468f750036469c03f8019002e27240a3814d00d2080c87e847101ae06940b7895f03d21022151cccd1806317a146d10b078e3dd400d91a70032003c14682bb05450f1e4e4814d021204ac8dc86210c4606041e38247077238e21e3c9c904d20b642328621021209240098eb882570424027839b062a04ac0a6815321fe116487e412b862a0e6c0278069025616241e38201010a03140998030878f0e6c0b683c70b130e6c877412b862a43a41cd812b02da0f1e027810900d20c5419e854f0a9a4a3c87e8421093e116408a8589229600c41e38095012209043b187d28b13002479d4459867a34ec76d86251dde0d7219ec35f06b615bc777412b809e0e6c042831507361b540278069018a296c8af82d0821301347ba812b029a04240919157038238543cf88a30b11072e4bf896109ce2552095c1090246455c0e08e150f3e228c09581530b1104ae0958b9b0382385491a879f009a07940dd81d503d601c413081e10ae216b435d412b97362b7c50281c11c2a48d43cf804d040e079429280cf055a228c0dd81090246455c1c4812d00d209842c48f1f0baa173c688844b039603cc0958fa120b641842198459163904ae0958faf2122400421980e517aa2e7a095c459025619e434086770dd61e6c19e8ffd01ca2eb45eac3671e650cf6186833d1eae3ec256fcadf17370e7c0e08e15037637ec02681e503c215c412281090246455c7748d3c95bf070470a92351bf61e7c026820703ca035406782ad114606ec084812322ae04b40ea807100d209842c48f1f0b9e146c68881cb01e62b7c8349089209e42ac8038193011a03946a38f3307de13ec27b90ba95bf081c12580d51bf607ac35d83f707fe0f0427b8e0d20ce42e480290a908be0fcc0728da0940b070470a879f114606ec7d549c78bd22b7a256c4ad099a113a44bd0c708991c368ed8f408213455c0e081091c22070402680690f3e081c09981e5019e344478f4109a2ae070470a879f114604240a68588821338543cf8261038248d4451810922ae07540f580710b120b640a98f1f0baa112c7ef8fcb1f3e1c345cd84331fad1c3644b870d17b215dc5ea4897938e15dc4e2470d8bce1c3235dcce10e4a225c50286bb16d12816386857f135315dc50248978e1a26ba2c4c8971e3d04261d4915703820e7c08484559dd23c7a084d157038238448ab839f07fe0fdc0e0879f1bf6081c451923501aa13dc0678261009a01a40f081e51e3e15c46ce92711352175428d88971c420f040a6810902be3ee422a8c511f7d11567e88fd91fba11542c44c5199d632847ed862918a23f247e384331f3933ae2b08fd2994332846658ceb19e232ea710cd7f08952e5620d8b94867b10cc022833c94f717a453d4e1d89a205ea70ad1570382384602681e50a323c7a707c61d252e09124f3c4870922279a706c08d011e413231ac635001d27be02981e488af115c4f7452d8a1a076c2964cc3a212330a702d09d2092158484a4a45892612445224e01831606547dc4205840a02126fec069009645826fbc03701c201d2673c08d049a47fa670cce119cd37ce07080db1ef937be2b88d9d09461f0a6f2c50d1d1137864b7855a9bb3409c2ea8cf489d712d42754dab8842127c22390ef1ad503fe254813b02b236ac015842901fe05946434dcf8842165424f8d6b1afe0c5422342c3802e0b0a106d01520a608348144dc983aa119a6e2c2e102b1370e95182489b7b455c4564db9929a124c49d4d9d9b3a14d26d9c02d003a04826d5c13b02b222b402581209b4f43fc7744d9d9a22077c29e4d998946473a01ec0cf14b600f2061d10f018500f630191b500791d7606d875c9b2b0fb49144d93884235ea6c8c2970481362e2eb83249b132c342488b129b070e8c8788ee895bf17ac2f28ac68e57178439545f7958a17dc56f4cbfa49232fa6bfc115023a00c269ed1931a79151e2f685469aef121481741658bfe05921b8c03b06e135d62f790428e1f084c88c434d896a0d32130c2dd0e1d08ce1198260843f153410f416d81da05b26b9d1ad231d35be25292989adb036c7ea474f85161d3a507c035141d35ae24f903e8f7311543dc488385b2220a6a2c49b1a891c96303872484ff15b413f4d67884239420d6c56d03591a1625886848e4b17943924d55853e44f26a8c1e303ca070c7304d4b80ae44e24f7c18d13dd351e1048207055a092c8ef46ff8336373212ec25d0dfd350e08f81170a0d34fe137820a9a7b14e429a823f24a134de19a84911aa934ce25a8d3c90f7137c43d4d238ada0c8268fc4dd10f527362b6828b139a09fa68bc4d510c1344e2fc8f171d9e3bbc685c27110e90d3608e834d0895074e10081d28f0315fc3c08f269a0f12c44314d018a3233d216ac49305a933b628691b099d31ef43044ce5899a3d52670cce119ca16146744ce18af215fc6704ce799ce33b42bb8cea8dff0fc42a186fe8a8f144c2c285468c1b062c0c4860c99ff0d244294cfb8af23cc47464cf789a6111a679c08d2485311602c8c4499df14648764cc185be405a192c2d105a609bc1924bdd8a1a) (q (ReplayFast.packedGroup 6 0x399e37691bd236d398604c83d29cbb046c8534e599b8a06640bd4c978346367a14cc23905313216642843498cf319c2438c96958717a42f58ac29ca315e466b4e4f86f6128c28c8f930dd934f624d8d40994f0d2c8d441a59f0a329a098c16902620692646c56d1a7a1d3a2bdc5c50af5276e7e189da8d471a8c26e8c8c9c9b443487383aa9c8b31c42488cc69c4304e40b24e1595ae124455f419f8346067c23b4e118196032417e88468f1b47143c646ed8bfe1bb2706cd3d0485369e6d384089bfb15cc44d4595911e1652623c48d0926311a0bfc60702fd37be5cc849316ed37860a883048fc30d143f04dcf8686464a6a7cdfb1a9d373602980570301370e28c8ecf062a45aa6d3c0eb0489350e2148d42999b0d146664da1860a1de42844bad8a7214f42ea8bac90ff15c443f4d9d81aa366606482949a9f353c10349e7819610324ecc9e713b1333628c83571999080e1018596854712541514d939bda4a4c6f68308990344ec3b4925b101a4a046404d7f8f22223c3934d739b8614f2612c491090e30926b3c34b22fd328660482851941354e1039235227d353e13182429a9704cc30184a908520e5c23d4d49963a122c58f4d47822648fa5d2c6010b22080c2a94b9787360424767436786ce2e942438b969a87180c8bd4d3d9f6a0912316c60308421122168c2e305fe18b203fc5d70b920b4c03f82d09a7714744474d218a36369a68ec3fd01ad01fe03f88a29a230cfc3f04cc3803202d2653ccc3194d11262f085db0c3e1122675c8571ae533362f087910ff5328620180d698b7354c3bf49dba3fa316a4ecc9d90916276a28fc5210a3d318626a85d510ba112228fc5d50a3e223c2244bf1848627bc1224be597e2121c5f2428d851a494c8e182ec98bf004c4134c519e72112253fc5e514fd302631285ac8933359c24c835d1b25301e0d180d697d70a8472e4bdf85b212ec1e84bd9840220fa5eac2f301ad2eb631284468e17109c385406d8bca01b405d4b9f82163c425cdc33521592bfe89a8bf695bf12646c94015960a143c2f2801494ff137488d4527815e135c0be417f9612240450a817f16062c2c293848114fe296e52d80af13a1149e93387710d5e149c57f4a7f82161c3c7424527a2b618dc580417f961228545818afb14fe2c2c2f8829d24ce24043b4876715fe498c20a863d0fce149c19383350f6605fc57c41b18af206c21e8ce0307a2208a0bfc10b02fd02ee05d886682ff135c0bf4a5b89aa1124227842306ba281602a818092ff464418340e98486091c074829692d717542ec8de0912f066c0bd463789aa341c08d84b10a1218dc0bd400b8016225a386c00b0e1925660058e20914f002c6e748a58016352a447c00b1afd22160058dee807b002c01e487f8016366242ec00b1a851bfe00586fe87a3002c1e847b580161ed2283c00b0a0d1c2e005870a908f002c891419180160642418c00b1c992006005896a8ff7002c92747f3801634423f5c00b11091f96005924a8fc3002c60343fb80160fea3ebc00b14b51f5600592188f87002c3e147c980163732342c00b0d091f0600587e084fb002c13e477980161de23d7c00b2241035e00580d68f37002c8694031801600c23c8c00b218d1e3600590cc8e6b0ecc84947338e7646c2391c58f0ab50eee5b683bb16e11c3e0ed89a08dab16d437e4529866a34dc2d785b10e6a14a235dc76f0f820c1a33ad0971a39132e0ed872282ff02bc496817f075a132a30bc0d501920a5444141f38ae602bc12341b18c9245b42d041af97d62f7c60441ab866a2dba00ac22b1341002e3fd801505be005435d81af0016185c25f8800802b00543d740bb89b2208a00ac0150ce901be245901c80d707c40f9401580de0ffc3fd801505b201aa00ac0150f1a06ac3f587f30176076c8ae41ab89a21ccc2ef86270ae21f2205dc4bb1d4901a6804902304263d2200fc1b1017606aa00ac4bb1d4a005408d8790802b00543b48e551061005625d8ea5002a007c09084d102161ccc3608069053a0aac0ed87d712a6229a034d25b0d823a9400a801f02421344085873300d221fc14e82ab1d76076c3ea888f114a49fc3f2406d85c60c1c13a8e3a80d339543b786490d8201b4034829d05561c3c2d1406b897601aa35dc4bd00d701ac034815a8d0315c4190467d815e1b42068c571244101be037806b01a2211c42e4077817601da33ac00b100118ee1098f4a8c670cc434f458986620f4a2bdc5d70b9a174c2ec85570cfa353a1e1c56f0785153e083817a8a9715ec2cf447189aa113a22cc5c90b9612cc69043c78d3246c21e2c4b508d901fe28e81c10a6d0026077800900960212004c0090c7603bc2a68085002e01fc0a4847302720f142d686250ad61424204407f80fe002431d80ef0a9a056425284090ad60f1c0b685ac878f002431d807f01de056425284090ad6021400b89c90a9a0424034820301ae16b4101801b05763182095c95912a2139c4b6400980fe04ac101800901da3ae414a8085002e01a492582bb85e60c12120c13b02b108162f08be11df500262a68241001204ac100807f0a96153c15d8eb304090aee0958241059601fc0ac80ef21fa129420742418c7615342a7854b00fe04ac100813b1a920a342e2820502b212943194205809637f40628084825704ac03f816d0611) (ReplayFast.packedGroup 6 0xffc0b1912f0bd628b40d58a36878f144c2c291b0865b3f342898585078e1dba12cc259065a0d9c07d84a5120a246c216892309c2246424986072459138672789250e6a17ac305876f0d32138239ac5710c0e0b844c98e77117110b648285eb1735096607d832d06ce17ac303842d04b2058c305876924b61cd43de8b9117422eec16a8b808e6b2e745be8b8f05aa2ee2261c649233509662f583ff1c9e182c3b4876704b245f48678b91171e2e343f891c1053a2e1c261816684b30ffc3b4876f0ece45f432482590e6a466c5dc8849179d1cd65dd8bdb23962f42216c0fb065a17ac39a8b8b17062e4430590ad0a1e0a7474887690ede194c5b68649085a0ffc8cd89b88e6b03ec1968367094a17ac48f835903562e646f78b77065e358c39a8bb2835742b419881aa923f17ac1ff891f17962f244dec60b0f7b15e43de491f9ba2231448f432d81f60d9c56f8327225e481c4918571068a0f0444c822b85ee003a07dc0fb11a603ec1158367225e28bc2488a3481f703ec48d822b06ce17ac3038921092a124448c890508420d344de89231a8a0d2c085811505c2182c3b486c1065a0ecc6b19078937b03ec2f5860b0ed21cbc7d28e4881f708ac1b3912f0c0e2dfc2f580fb0c16393c3b382590922298c5df40fb8bd603ec305850f0ed21cbc48f84910dfa2e2248fcef5137921262898415206508ae50985eb0c121dc4357876924b61b4c11583671236212448c8921123e24141978b1d0875247e24f891b0c0e0b846b190750766247a58ec4ff0a0246841e9484990920d9a57dc0350dd1298e2899033082a2ec2115c5eb0c121da492d876704560d9c12c829d15d21054940863d0a262bbc7278ae1065e2b8a424c6070f2f12a4916432d90923d943f98dc884b344bc572422b86ce17ac12c822b1246241433a891a84572bb42f586090ed21cbc115425986ce44bc48d89230bd62ae419690db008e18243b4917d0a1e1e5c48f8ef90766107c12c4a3194ba121c53149bf98d6121c64d425999f2482c5ac8259237524a657d848d1639211660e848b1835210e625848d17d121061ff8162907b0c9c3f1464b9ace058a2becc4717c9153e902854e8abb0c9c791436786ce23fa270c8b9125247bc49243bb89a206040548d871a0e12c474b847086cf0d9c2f586070c161da492d83bb079e13842ae919f02c615f4268817b03020f3c8cf8a130332026436985eb0c0e15c46c38137107a192c5b892011709192e92d84132222192c7a2483d87023bc2325c50b053a194a2bec5eb0c161dbc324876924b61b040858ebb0c962dc45d5832f1eca2e1451881d51d2515762688607097639640858ebb15cd138657283cf89a2046c2588d3302f611c40cc8357232e46621ddc5eb0c161da4931872f06ce0f3c270857d107a0eec6c38a128777467c92d83bb0ab920f61b384d10bd6182c3b4872f24c60f3c270857d02f6066430384bb1b8915f62f5860b0ed245f492d872f021639cc75d850f1d1a392419a8b851a4228c2270c3670bd6182c3b4872f24c60f3c5cc85eb0c161da43978e4924b626fa1e7c4d11a0e046c2588411030205ec238815f064e3a345d990d507c22e2a1b3c4e1079e0d9c5098ae515ce17ac304876924b6444420983270ae222ac14e816715dd13862708aea8abb2e645d38b7722862e2a1ddd25b0e5e157473583ba8abb2e0c9078b6e89c317ac1e784e106ce284c304876922fa373c0578b99174e104c68644e1879e0d9c57685eb0c121da43978e4905522b94304876924b619d475d8b84879f17ac1e790c11e6a45fc193872f24c63a342be43cf823617ac30386090ed2498c2ae8471064e2ae42be84e102c60d441e78aea89c317ac304876924c6046c2ae8471064e2ae42be84e1177915f68f48d6717162ef45d38e651765157625a85eb0c0e13842ae8163178633a42bc8bc68abb3a6c5de44e189aa178430384e102c60f3c1a8856f24724452270c5eb0c121dc43578e9b174e40ac5e543cf8bd618243b886af0ede19243b486d3107a0f3c4228b8510862e3c2a5914d0b3e168c28084e10af90f3e26a811b0bd6060404c83d3079e0c9c1d9911508222ee477c855d19d120f641e884116fa14042cf84ff0b46062c684857d8afa468a74dc5eb0a1e42b4193911508223be268bc327021611c24ddc3f702c526e630487690e5e3a341938e4903aa143c8be89b903e628ea4dccb9d0cea2e3a08bc11f022e1fca115ce8d064e143c2f589b91a2e08ac4de8675137526e6287822b1376483c4dc49bf83b60aa44de8ebb137d3a4e459867c9d132d4433a8b149b9f436c2878ab91a43075419381f2863f0e0c18f84468083036c0204a6b8a323482294c4910a5117de2f485f68f0317b43c0402183820082253c61f094d294e28d8dce8c27092430982468093187c024804b03010f6e2f783da8fbf01848b7478981c61f7a06cc18f01b10106020878890f30f2443c40218036008207ec3af01f9159e071906483e707cc2b3892c948b29ac522849514a539ae74885b11cd525ae2e5896a989f00740568059230d2fe693381b10edd2fb62ed8319087e48ea5cac33306622c32151c60705452e4e5c98bf9090e2fb25c9c48d0926313a2a7cb9517250406312861d0bb604042a74c6190c645fc63085cb0736155a742ce5d22fd39ce5d38ebb1731)))) (q (q (ReplayFast.packedGroup 6 0x25241e3894680d3308c8d58c7118ee07c462c8d63076601a20d6c11511b201ce1ba925d11fe06b446781ff0bd60dd492e91ab11fe083430487690ede1b4c34c832d00e60f4c45e88bb116a0cbc730827e87a706b447183c7144501ce4b6893b119a01cc4a0432d8bd618243b786992356100c8d48a9504fe238c45a8a23078e239a106c493092224cc20191a9152a09fc46e41ff86ea46ac08a88ff065a0f4c47f811506ea0ffc2f586090ed21d9c89a925b23564974104820d051609fc4e481ff0c76129438481f11d823412384c93d126a0cbc64041ff917a22ec19781fe841b2354106832f11ad0f4e2f586090ece44d4466897503e22fdc47382e31a090cb68d5849307fe24d445d8937065a36e21bac91306ea23ec47688cf11e60ecc189888711f10dd608a83d30bd60dd21e9c8b70bd6182c3b4829d07a6238c4ae844f882a194c285905487a717ac305876f0d3247bc487851920aa23421bac60b0ede1a644a488d906262b4a039c32f00e50c4e2b88eee841b083446c422f87de0c4a106d28111b50456117834b06ea083408a822f06960f4c47a848b089e18944308a0c889f0d2c29d87970a3614743e6888e87a70f4c117834b2372329c1ba88e3144e2e0451143d3845e0d2c1ba88b4841b08bc1a5820d06eb15c423385d50a3614741a68b2107a50836117834b1416083431291b9096a111c2088ef91446144c471420d845e3bbc2ef834b0a7617542e785c9058e329c45a820d04ea17ac304876f0c920dd21e9c4b512b10dd62d18a26841b12d431d820d029a112a117c37511fe045445b844f23560a2c117830705c60f4c2f5860b0ece44d45fb81f1126a12544b3422f91fe0dd4227874f04d209fc4e488b70516045431d849f060e08bc47a88f100de23ca117c2e30c1e1d9c89a91ab17ee07c449e860f0ece44d41718bf703e209ac8d58967126a01cc1938709045d0f4e47a849511d501ce30787710d5e1dbc34987690da6212427f839507a6062c03986e886eb04543ae837511b629fc473444f822a101a1bac8dd022b2e3c08a834b194e1e842ea8467144d045626681150ae2254c2e78536822b0dd408a84cd01da441c04284b1089d04561ba88ff203e1f347dd811d022a1fcc38b4375899a2e64258840506ea441c042844f823a113a1bacb99099a0dd48318e689733289c5c7c4b1171e0d2c5d64b8f8b3a102c07880eb224a23423aec8d5092a2372371c6e30eb9230e5738ae106d62bba0ffc8c3250222fa074cdfb03fe03a25c5c6030bb611ec160800e8d67052c3594b87923a1f1c065822e970b124c9404b71812a024406280cf1b212c8604a891c95b3127c6a04523a202148a542cb4d164e120c59a4a818f760c1a14ccb811691014e02982988f332a145408b710f322a32541cb2116462c945c08a82934726944d58d3713452b4e45f894723de23ba55ecad9157a2b4c2948ab297073a245914b819caa40f48f74b2b936626c44d7d171135d1cce28792730e651e6e141879a8f330ecc3cc49f9970230ca4f4c415165527664ec89f913d2120c4f14b81890630a2393ce6d0e4d2dfe14a830696fb0ecc60f41af95a206ba51aca35187d210e421848709262fd25bbcbaf090e2e825b8cbc5150d2dbe6a4848709222cb258ed09b0b0a49cc3bf40b5830202d406491528f6f1edc7898c6c8f6f31ec6088c768d471a8c3db491d923a090a568cad1163a31a2531ca6318e92c76197833318692b4619883331841298e19a8c3a949730c42488c1e947b4a1c6584a3ba47a20ea51bc5771ca128d619a8c788d471a8c65b84db19391ede3518cc68d9349243db8cbf09b632922e6c5cd0bb21b22517cadb0c1528b602590f883eb07d423d42e986620ccc52542af81920bf20c3c185030e0abc8ba82e8888b11148c040a38146155a385cf0f0e1600c24f9c02d06bd1d867b990051f321d847f349bd8dee003c8d691671f691c262b4851d0a751b9638486e4909719946e383068c7718ec4258f3f0422403a31dd0250c76402a4ddcbf3193e31d42428c128d73038c127827b0d7248c491b9260924726ec702838d1245246e01b80351ef11c26384891a93773dbc7a985611eed11162228ed48f1b17542e5878c82c305840018dca937342fc82885612169248e85890a30ac2412a356c5790aee3272336c6ad0cd9247e4eb83b313e5246e6068c16917315dc904466d9922333c273866c8d5b47cc356866c8dcb1b9460a46d986120c146cf82651b31141e36c859e8547300c1518be88777046c1dd445b9b7e141c3fd431380ce0c4c22d8dba8fbf084c3ef4849892a140488b90c8879f44bc1e747f19c562b4467a8115023a1fca07dc0fb14f91ef60488e228f2f12d41a5853b0baa112a39ac5b508711b56248850081f703ec57844e18daa1f9a216c59f0a0213fc2d18d0904a6062c8d14259812a024412340fb81f617ac12c860a86cf127c2108cf684b32bcc3de8af68357143c8568d211c9103ee50981ab01f6181c4dd88fe835703ec1fc825906ce03ec0d583670bd6181c4908923120a12447488797123109661b380fb0356127c210877709a6111c19383f90bd624844918919092a2ae20d5c5eb225e0fe4305876903562ef45d98f69173106ae8be86071b9e0fdc5bf40fb84b203ec2f58a3d137a28ea07dc25911a603ec12c83670c0e) (ReplayFast.packedGroup 6 0x483c26e84df079a0efc1c943b189aa44bc08d81cf0132039c0bd819902ae12d42c4817e826704cc02e83b114e229b4528852914b90ec602e81331442017493387690e5e179450c8a171a6e0cd42178530826704cc02e83b11332499c3b4899107731cbc4c38989076b0cd427042e98b6a1f9a099c2e9076a12c409988e6876b0ba402e8a7103b628445288a5d0bd60cd46ed42e985d20ec64688325896204ca174c05d064a2884933876905d21cbc2f283ff097602ec171830704ea38ec52c832d149d0dd619a853085d31cbc174832d147e124c73e42e99482076c1748530865b0cd40ed8530864b499c3b4872f11be0ee42ac85308267046c1e881331f750bce1798311885e076c248898885e714c46cd8e4524ce1da43d9843314ad0b36105826f060504ce073814d12bd045e71c8e5f041e34ba074c273060d01fe1ba860a80e7076c4fd405d80ba146419240699252121c911405d8622045c166857100e601fc03482f308ce2dc407485cf12a6119c28e85c90bae17542b8805d0fe604cc1d882d702ea19bc12342f380fe0c441668571022e01a4039834f16e20c9428e82f30fe50c9682a82cc8623045c03982cd0ef6221492e87170ae201fc03482f38b92175c2ea8d4f02660ec416b92850769059e09e832480e701fc08b8073065a284a039c07f0c0e01cc08b816314262fbc30787690ede496c3248af315ee20f42cf87b70afe15e49408cb280e7045c039811b096211c41ab89d11ab615c4393407385e601cc08b84d100fe01a4166857106222dc407484670a3a17242eb857100ba1fcc0898133245e059a1dac66f04850176054811900b903a60748d4e86230bcc1a78117059a01a470184bb20aa1fcc1d28d4685e70b342b8853d022e1344166857115420b3e08c8a0480e701cc08b42cd80fe284a12ecc23222230aa028c051170d074e210849f12b1059e16b866f2506090a08bc8ff00ff01a41e9861100fe14648dc86f11dde180482a86250ce645e40e9811701262a5a08bc3410bbe1f5c08087c280ff0f4c03f8d670c2104562ea81171e2101fe034861107a62f7c03f81150ae21e5c171825d04ea0b343f1832716de1c9430487690ede1d9c92d8649219e1c940b39281222232146448d7119050b3616c85df0c0604ec3f0853684bb01a43cb82f1022a15c40e8824282cf1edc2d08b24822b01fc034861107a62f7c08a82f102ce2dbc20e416785b212a40b38083052a0c2208acfab059a09d45b7863a80ff184403482d907a62f7c1c482ad0bbe15a438b8115080646a492e82cf1aa601fc1da85cf0bae17244e782f317d604ec90f87c323c605140a0887322a242a47c490bd208242cc188825c8fc317542e78d8a859b0b64166914f03751e662d18912859f15a438b925d1aa60b3a3cbc67300d103fe16c80fe87a70f4c308860702c6407a3aec2d90236073c073815c823f135408f81808e13330c6d7463f801e0bfc176463b944e28ac6eb8a24835b134473d415b827606b42528a2d02b518461e988d10ae20a24141853d152a0744123455b82ba055409d84c089874a5c445855a83a70a7c0e9444f89f2339220fc421093e180c09d91e0883b1c9430483758ede19241ba8a2680ff01fc29b43d380d20f3e16c830883ff289c48b885b11c106b6252824082cf0b64456406980d2181c0b381ff035a2a345478a93058f3b448cd420d956620dc55b41ff82ce083416381ff151e0c4c3cc8a8a858f03ec08a81fe841b01a42ef84d1041a07fe505816780d2181c0b381ff058e06b42b883d313650b1e07d81ff058e059c2f583cf1362182c3b786490ae23bbc4d743d38bd6182c3b786490b3a3bbc59543cf822a27845008a0913aa27c445489f6822b46ac08a4375944645c451242c780d2177c268820d03fd09fe4a187e0841b15c4106862683b320dc515416780d2059c0ec827f065a359c50f848b092a44bc521427f80d2059c13f82c7065b083434042c7865a289a0ecc069079e059e0ff827f07a607fc2b88eef00d207fc2b885df0bd6059c305820d18920dd42488769053a113c261416786ea07fc2b883b500d209fc14e85eb0bbe184423385d50b9e172428c8c49058e292c86584510c7622046398c5518de0ecc3058167083a107c0f88767201244d40ec81d70c55184613f837503fe15c4034829d0bbe184477783d30c7712446648cad1f1e3312308cc4922ae02fa1bac1ff06ea1f8a261ccab170232a21bac1ff04fe0dd41e9c5711dde2a0a1bac1ff0ae23bbc193806903fe15c42ef83b5041a31241ba84a3041217ac304876924b610ec94085eb053a18243b39135154a1dc4357876f0c920aa480d900d011e07c42168ca886eb07fc13f85eb0c121da42b8829d06ea0c9c233850b0a32194c2f586090ede1a64261841507a631ea261ccbd19720f1c65a43758bd618243b4925b06ea1dbc34c83d3250232e41e38eef19690f4e2f586090ede1a6463983c71dde31ba1baccbd250231ea0ffc27f0bd6289c30581ff14490cb651285eb0c1207fe0ff876e84ff01a430381ad235609fc08a80fa84ff46ac512829d144628747c78a18841b173c82a41ff898628aa0d6cca702c504563a7863f24e101ce2b485df1892173c38b4069822a01cc4778073022a22fc47f8375035a09fc308828b00e646ac08a925d041201a4933876f0d32)) (q (ReplayFast.packedGroup 6 0x361a036c4d703d205f40899190808706c4036804314d2010c0d8863701f905c61ef83e1094e312207ec0fd008644bc0d840fd81fa010c03681b102e215ac39590e1001e046c0e78373018105c6036817101fa28945158a270af21aea07ec1b100da135c021811b02f6225c4e383af01fa11342408327157228920b8d2670c1e182c2f583cc81430adc4524043836201b402180af09ae05f46c386a9036201b402180af02fe0f240b8848116de07647fb8f8d20d6062406e86610141076605784d702fa361c2b9814321c20dfc23c819d09e905c60578d8702e241f47fb906b1f1a053c0c486e9006a3d8a0b8c14d02a240148438f991ee6062457d4043836201b40218119144a076451341198ad6447a021c119144a289c02182e302e228aa021c17f0232289c512860703da08343b4926700850836292872f062239220f6c50f0c1e3bac35d857920b9046617482e3023215d417c8a2a823306c4106806d0ad60ba426b889702fe07b408c852503c61f3470883f7148a02144c182f31b8e00bc146862707760bfc75943bb861205442c442f389ae15ac1bf855285d301b40f683070b5206c426b856b06fe14940f189830aa6199401792530c4e076c71c420d80da15ac3e688471b3e0bf413985ac83db05fc0f68adb0c121da43978f3d1c920ba20f6c52515b6374417941198232471a0bfc1b100da05fc0f684d7015e05f40ce8e0310021fbc183826b07f507b66c38823029e02fc6b481511d6505fe0bf8a2510f628aa0bfc3f900db04cc0ea81b102fe120403681ed0362437489789c683db16bc30587690f66345c920406d82fe01b46c4813303aa07b42878725077507b6754884880db05fc09981d503da06c4240806d0b6608342f590dd0a1e2c52036c1b1083a43742878c7700da31ca20ec5e509c105fe09981d50c1e1da43978e490a62107458a832703621494198917f02fd107609981d50a4a183c3b48eeb0b5e1cbc7248b82856f00bc77241ef8ee21abc3b786490ed21b4c67e842c835b06b4384915283db06c429281ed026616843d1828b060e464433341ed8b3a221c1458133060e07541718633083a14942f2926705f2219c3b4876707e61cbc36091351c92119c55e829d17ee3d9481a90dd0a622a9415b81ef03da011407a85110b1a1d2c8f386390f8a21f433a886a8c67221c14581b1060e0b8c09981d50a4a13446e689cd07fe02640bf8881116a1da472a8633156d22d63978e4916c9220605d848111010eee1dd8c3c910f14942d048818bca14945c18b95215916860f18132879b2b5c70a849509162ac43bb8ac6864b42142a19030836323fc48b891124ce23443b783250ae606c42d08573079921ee933876f0c92466c513487387ea05fa437c4df129d212686e8eeb0bd6385241ec333170908361068ab48fcf0b8c57f43258fc2075419243dba19e44d41ed405180a2184a21cc33508711f8609988fe82b712c46de8ade81ff03fc0ad83088f3300b46a145f788a217da22cc45922910bee885800f0eca187c0d184f908d2099417d82ff1b42005c73880be8f2f13c41fa8d6321a2003a3c7c4b518c11dee2b88d728ebb0a2c64642058bba081239bc5ef10f51c9e0be86a903011ac605281ce8ce736744184325864a182c3b486118e5e0efe7248910864b17ac47442e9a06a29ca099c05d05d204cc1df832516ae26dc0ed8b65169e29ec8978b36864b04cc174841d06490eee665852918ed04ce1df861100ba0eec099461185d226dc1df832505d22c6c0ed8b290b670cd41da85310ed21cdc30586b10b660aac34f810b0132257a20ecb1b169e14a459443bf85d2245a192c2e900ba2d5a174c05d24ce1da439782e9083a1c9c192875d077e1844933876f0c921da43978725233626c40ed85310f660c9c0858471090229fc59e43bf8eba499c3b4872f13660efc39286728ebb499c3b4872f13563c845a4432596a6499c3b7864906490efe58b92670ee21abc3b786930ed21b4c39783bf13662c1c0ed91f90a611c9e174813300ba1c9c1ddce8507751c9e20e92670ed21cbc393875d076a18423aec75d13be20dc4f0475d83b639245914727883a01745a9883716a11c9693387690bca0ed44d18ef5164516266938e8f042638d2174d2670ee21abc3b786490ed21cbc02e85890e4a0ba4486890b12261e4c45b81db0a621ecc193810b0f1e10b42458ad9120d1c96099828b0ada16249338767219e242c4848fa71c0d1846308867383b618ee7248b148c23499c3b7864913aa466c4e945a18bca232477a8976876b1cbc1da4589883a499c3b7864900ba0ba467284d910ce0b8c18382750f310ba6486890324ce1da43978905116e21bc19a82e88ab3076c92044e18bd62afa157c0cb055d119e4fa89d30a52277a157c2af060d1076099828b0ada0c1c1718fa705f10f361458fa70ac90ee614583ce87630b647594325a3362d42099ca2b076204cc1dc8a1711a20c9493387710d5e1dbc34987690da61cbc20e898f077e0f344c2441d91a2499c3b4872f03b614c419883cd14290c9619288d7116a499c3b4872f03b61ecc298810b064e0cc425688d4879b12d43ae43bf9bca0efa1dcd2670ed20ec41dc92670ed21cbc0ed853114320cd450b43b180ba2882099ca2b142e01740998a2124ce1da436983b111a10efe24a84ff0662) (q (ReplayFast.packedGroup 6 0x5c04880c507fe02141b18247073319d487a436387f20d8c0de83ff073215a481d871b04aa16b21ccc163018a02543ae8017004e07841e987a486c7033427c431b8ad243d2181c93f12f225542d5896085a717bc3e48e0c85970d244a94255819e166a114cf95071e3c620e1d05f20723f3c7ff9085099e3daa0d9c5df19dd049e0e18126835b426c3c18546831f1b1c4c0418da0ba29c209ac5651c4d04be2b29016824f08a46ef8e5a81ff03ec49540f98af20ef2073c0eb07c9026616c80fe812f15e48c240938afa0fd44ed408781c636dc01c831a8107198c4fe408191563bbc689805b0e91019e1cc8d12807b04ec01e80810106019c23c860324ea0b4c43f829f03c2015c0aa4067807a40b4156808108a20e240498095010e024404b8f8d1ec6411c83c8fe101b6095404c922b0276019c7e29081031a03e46ca40998e52283a033c03d0dda24c201ec083010211441c481c1007a14fc1bd8e67055a019c04c8093012a024404b8f8d1ec6411c83c90731fc2036c7f283e90dce47ec881812f1f8a0b2c835818f036502662ef803d0a32020c0e08e6701020bb49128f4f0f8621fc25090f31b26284a01ec0830f3e37c406781c1007a1d646fc80990a6a15c41818a128133020c3cf87590bae34c2041c0830e2e46ac4ce91a907fe017409480991d8e360a04cc0991182214204cc71723520d3c3f985c90baa04d47314083933a01740948a290252267402e808109461f8c82a8571064e142c28c8b5d1a9e020c04c80e719c21cd2073ca03140e275c48f857706c6158a041c5710946184a040c1290106267402e8081012a02443ec8571048d0206041899d00ba04a404081ad07360e9c0a3814d1dd214dc82a862501ce049a0d6c0830a7202042548147108d049e0c088e4810302042548083024e14e43da85c9026a2122093c1290106267402e81ad0dda2d7481681270736164c3fb41ad810602041d28539237214743358208824f020c8d4871707360d3c1d38ee9024e04d43f940838106115402681ad0fe60e9442941ad8106049e1cf84a922ae214c2ea8ee9206e2062041c3a502121bb4041804d0212009c04a8e370ae21ef478f81270bae45143df408388aa01343f9878f10fe14d43128083081a020c92c84ef035a234203fc5e700fd1fde3fb908088ab0e9422a4849873e21a2423c39f1dd1198e2bf857913f51156254839f005604d422a40778196099c8f64045808a1dd437386eb2206196403b828087cb0f943318d5a908b0f2c02f471181ea1c423f6c3c908110696364817f0349028670f80a08efb363c6c68626877b143c1de47738b26420239ac77321ee2162381c48510991a8635d83498b9e34ac2b890550a6a0d241f086a1010a450406581fd04891a861ea8675801e33ac94882ec830f061c17744a78ae2177c0578d690b9e129c29a4643899a3d0a2f7d2690c4d14ee33a816286df14bc3508734832f17bc2bc9162818f038432140b58bbe14ec30e85da8023137c3818d74800f02d40b7400587e2150c00380c7002200140cb836e811b02343be479184fa02443f6478f8fe6464a395c1e30d63159471c45a79b9a07822b2c99714dd147e00e8f75017d0ebe28c85f922d621d413890fd1e2d0c8e0ea813285d3077c0ee8030840327e4610407d81c201f20d8c3c1062e0c8c42940ab972e22aa005c17f0c0202ac0bf87910a4a002c1748132823f016c02a8612801705fc055811b0f2214940d884810c1e1da4397800b023e0c9c395411f89aa11341d7817a801702ac08d817f0f2244bc08f85250362120430787690e5e1dbc25a8e2d09aa178444b8d63001e147c3958327089a002c100896a8a3f15b426a85e10aea169c2b28af083631ac471684d514b6147c08f81b1174a08043c7922701ad1e4629281e30266284a395c5311d1a0754099811983b62712055c11901561cac2b583208e570fdc68a83fd010a02fa21fc1db130902ae21184210bb217442b584d50bc20fdc4b790fb01561cac3c89215087e361c3e6472b97b205fa0d2c72b034a326a40bc33519f520062b78ecc8d77177c35d47ef82363d0a3f5c50d0a911f165c98c188e9712fc5f1472b834a28f2392c0d501920a5a384c96f08891ba600c89f288971e4422546bb8ade4362033c06100ce3d7a01ec34f068200f43e141b98372095467946a9a32205e233ac34b022a14d2335c5df0baa173c28d81668cc3137443741678c061f5c0b38030807b04f423c803d040d18ce2b8851d03ba14ea304c5d512861e422f9c4dd226644b22ddcd6b06ee223a23cc60308f116ce26684b11afe1e441a284468b5f134408d83511e8503fe25283d101fd163626688a6878b15a493d83c5192634ea1e1c3c30a3a45a22c4c60121e646ac6e1805b11410f0e529888f0785144626e835589fe2d7c793434386860d543eb415b8afe336a07fc15b01fd13d686b83ae877b33ec1de881689c3076c4ca4479854244c2233cc5b1ae9107620985f30b750f7e26f8f28879b163c27983e68777310419a8c7c86e7309442243118ae608ec3f042f98b5e3602179c09501220912174c5e1039e199c054823903ca495444183af1aa90a360778380841b04ec1bd81651eb61d9433541ed89e226e208fc0a9023d00a600b802906be48520ecc0d50b3506c668887ea82ff010c07d40fd82a2) (ReplayFast.packedGroup 6 0x217409e405580a2015468780a10276127c53540a18142014402a8d0f0a3a10843018d450696126c3d0814323c203342dd40a180a20154687851d084206ca02ac49f0c3e386c2e78943069215c402884210bc218b422386f7001e01545c582c1057e008c17d876503460bcc8d687dd0faa09fc11281dd23290156176915f010901462eb80551dc244bc02a82a1053e174c30184210bc2127c1b38ad9088e0284312805080ab0a7c2e980550b1a031406780991c160da444c405580aa0a7c15080ad068600c2056c0cd083d015614f80ad00b2016c02a811f0852189424e8181067902b62108573015a1bcc02b86128853007400b842118a2189408f81d286870c546b5433d8fc224520b3c25b1b8104f601680250056223c09e8d4b221e1ba419e834302a2059a1a1c429054200ac71481b2867b0064012802b06860d2436e413d827a0b6447f4167805a006419e8798827b07540b3813c836706cc643413d854204f4016801900560094447860310d2321c1bd833c82cf0a840158025005a10a400c84a9188a053c2ef82ed0366059a1a1c5df068614cc38645038a36495a275c4a711fd122e1a783410fae177c1bd851907861c2a243cac50bee329223cc1c113dd11b6228812b09be142a227c2690f76090a065c0cb081d109637e85b508710f6e1ac835f00aa1b421b7c1db066a0aac36186c50d0e0dba1b2cd3f1501048e14e85f5226a1a0c81982b90a921044091836486230e1c024c0491ee90326076830881271094049844f0902109404982c907b6123423682d9090e339426780d50192068c23c831103c602dc5bf431191320c4418344878a0621cc09944798ba23cec6bd446d812610941648685019a113a1edc093084a0b24267890685931094049863711fd024e049846d090e2b92049c42508da121c16484790afa31940498bdf1219024e2438093137e2aec933829d02661d9c1ed81e305c620dc6828c6688f310942368487090205fc16c83d1120911b62368ba9084a241c26884810a1213648cf8b7707fe46345d5446d884a241c164848107a20b640bf857d192a0ffc6338837137d0b2616489070592121c48242c98592109424084d1016e208c3cb89531462289c225c2c714490b262128481016e181c4dd87c5108617942bc82c8884b2dbc212848b05311096225817f090211b4645888914be2544212886288db125457e84791ace11b223cc44b02fe120464a8ac30c161da45308ec324c61354431811b14d2104463f817b22ee309a212c42508460ba4281444b8902112c16c84eb08da135423c886289d7046c236c90b0916241a225c44b023623fa225d0c11426120429c84eb0a4201742b8834b08da07740ef8877089514e65738481091617a44908bc108e20c9c8564521977a122c5d3451f94ce1984095450b89b6258a281cdd900b902062418d2c80cf15a48798067010107a626b817b03d2272437c874b0956066227cc5eb235d021e1098086815702ac77744f5865e475a1e1c52117b10b2e71583c28337227c30f92550b4e08e47b6819b24ee07941659268884f00e43ef41f5884e07d2277c14d1c2d13a610886b8899f134472e87ee87cb0b7c25e83d0875f147c7c140818ad20ebc87983e5068a0202250cd59181111561eb866f1a090ebe8d58a53075d0fb61a088aa810727f404189a885331284010c455081a0a641f68b4d088a2d1401091f1163d008614c83ed169a11145a290f3064e2d3c28c840d1e9e133c215880d165a399c01091a4888b133c222429993562d1c26783ed0531133e50f8aeb07721154250447989ea05ea120c4a9048111565a58b49058e2d3a206c40d08f22d2c4858a1f094e115223cc3ed081a058c485440d968a11e41f68b4d121610340858d87143d10365a792670ed210343d9447988f212861f68b4c88f32d145808b1306622d3c93387690e5e103429844558b3a101a14ccaeb08aa0a645a54455969a2a1c0f88a1f1f9a0a2c3b387e7060d0a665a68299150d11160218aea881b076c4d543ed87a62baa1f2c3af1ddd0f5e1458da687a70b7c2a08614877b07c481682cd8f760b321d3cd2f074b3b9c1c68ed687333ffc7fd838d1e6d0c6667a805c86070f243f042c99b52208a15ec26922ca090a0e5c027002e3822061c0c307d60fcc85240c3a1420fb485740b787f20ffc2b480b70962072c29a81e106b6147c061424782c623fa0e5c0b70b9e030e2b483d6816f15a406181e10b92449c2b480c303c202dc1ff801d0a3243fc7a8850909a20fe4123805d23520c9c0e58302848f030c05b850909a2077c46841e189d214da061c3f907fe15a405b8509099a134430f8405048e177c55083990a6a030c05b850909a2057630d82df11fd030e1ad8e1303c2030c0ab815d074a0b8416482bd06310e661ff8247016e142426884cd07f215a455084050a36147428c90ff0a6611141cc815703c224641d2c79524e21db468243998dbe246418dd27105a74544682424787fe02dc1fc85690bbe091c29b91a90b9e175c2e4804f19ca2252123c3ff009a101404240b7816e13e42ef83f91ac6068c007831a816f15a42ef80b70b9e43d205bc40507f2091c16981bd07fe058c05b8d630ad2177c29b838107310d8e07d8af485a710140de84ef0f8221041fc85690bbe140c169424787f2358c2b485df012a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c1844219865e27a421a421781321dbc32481ea841b02643b48197001e00f43b7864924b6181c2dc816303960a9c21b81eb9652466c59141cb964a2ccc8a18b06832f003c01e80990ed2496c0e58903120a240419781968397003c01e80990ee223441a489051202241c35d840d1aee245a0cbc9051202444c483400f801e234400781cb007a065c266840d120e01bc48441cb81321da49318e2b102220ac40a88071c86139c41d41978a320c640ee800f03aa180404c87690d82182411085d300020264049876f0d4e22dc10b81eb01321d9c483890908c6245a007c4d50c0e00f40cb81630a320c640ee80990ed21b040ea86010ede192435381cb0c120884000800f04ea083410c89b2801f15c428c8225235a0914707800f1c4a1c8a112c9c9017d088628c85df0c0233340da85da841b02643b786491165072e0e588b3105d065e01e858901321d9c8678a1d143628945138197145506d62ec829b1cea113201ec1b5007a080e16c8a12836b02643b4851924b60ac47708327012606d44089111101506d604986010ae202ac05f85191dc20c9c1f681b5056202643b4803d0bbe496c3fd841105b210d457240cf89d6284a04cc0cf0132499c897891683eb125458f41b583be34ac02e4099813206d20e8c48b1155026616c80990c1e182c2f392670c0e30141068e44836b499c57b41b3989205ec92a85a68117022c213419f811610b20c8c08b045d05ae045878882cb022c315411d81161a22084c08b07c5041e0458586820b022c110410181161ad2079c08b0c710276045917281230274755403d8a32177c300803d020a0f0c0488e6f23723bbc378905506821f643e187d702022392048c519020a20fc8398f4f071214fc0848f63020e1bdc83c8fe50dd6196407980911ada3e32079c10520e60e2429f8f4f020e1bdc83c8fe50dce440c1a783410a320f0c75a85df0f8603cc3fd41078a32214c0b24105807a04147a7910d20f215347a783890a3214941ce839f072e18647b191b91dc2214c83792511f1a0cec1e5922b10da19ca082c03d1e9e146430085530c8a44341ce83970c323b84232876314f100f601e91b702d500f62ba8519023a3d3c01e907d07463b84429906f24a23e3430791590ede0f0432490790b3e0f2c52740f3855a03cc08281071f8a19a47f0403d807a024a0b5c645073a024c83e41658c0220fc101855082b30cd40ed836f0b6e16e42978f470871055e3cf844e81ef31046148c210e0a30ca077c4a30ad2074444582850b5903665658caf1cee27b204ec1031af9017e83382112081006607789c91f1a0214883804b20de3e8c00c907f00be41cc0ab865f13363fda02fc01920fe02140259107139202748378fa320fa3e347fb818b09fa017c42283c9221a41e204ec08500963e8c00e89c91f1a05247e28ff721fa114425292650cf2486c3f68c0a80330214025801d003241cc87e847308d2056200cc381220e021402580191f4641bc80b809d20fa471c2aa409d890210cc1c584711342076c52087e316050066045808500963e8c883906f0702405c019801d002e006c00c907321fa11cc23490ff03a63f1483e91b90012018c07a84330e7a2514816892f0ce206d419586308033021400c809d02d63f8204ec08b13923e34042801b220e41bc0258fa31fee03741868381202e00cc07b816520fa05242aa8fc50792178c04e82ad0cb603646f5906b1b8e40b20b2c48108660e2c30d8edd060624e20abd1fb23ce1ee483e81490e223f1209ecf4d1ed6150c7bb413b8086243208ec80100b903fe2b4853a81a73ef46d740c5815e257a045c08b018a499c41c40cf8126183a062c769018a45f467c8828818b1da440d87cb0da61e4c2538cfd1009022e04587fc811f13c486f8e3c8117022c6d8883281170a644198813231612dc25f82df12b6022c38c86d71012203c40184db0e0639bc410408b8116023c59890c510e102b61788bd481430a2c4bf4051a53e0922027c77700461084897834d009e218469e86251ac6014417980a103a618cc47f8625015a35441578fb4815b092415787c6814318941bb8503056e1d34124405180a20dec0278adf225e1ddc0118ded126249c472080fe80a3126c0278d3d00a205041d5405188421ddc027802309362b7c23d85fb1bda0a2c1b1404fa25e126c3bb804f0fc201448c5891480a344bc47f404f809e0d2c210834d0bc21d442fd912f00460d2c48a817f1219013e24d87770046108430e85c70b9e174c30f8e4708922184628833f0dee003c8b3912f0b2a01443e3891d0492034c134804e80a31bdc00789bd0382367c027c8570736067a011c02300aa01442108d6b093e349402780a106fa02b430f82fb24a61d9422391ad07c21262056cd6b06fa180c21085e12202387c3d1819103a502866b585e11b5643fc30f8ec8809f34946b5849f225e04ec011805500a2180c21085e10eee05941bb85230b9e0bec92984490fba46b2011cd6b00460e5c02740238046127c897813b00a2180c21085e11a82111c08e86250c3e096448e81f51bea223a027c0231ad6127c09d80550e8a3e5c1618315111e00c402781568047127c09d84210eee15cc1b3875f06a6096402a80510c061084221847b00460c5487f835d01420bec929824304d61d940d183fa814310842f08d0f08b6) (ReplayFast.packedGroup 6 0x18842e182ff1ade38840068117026238e46e08efb1c323b140c7818d085e37840a982e509c61df469780f501c2041a08bc013004d022604484008123317c39240898b8a022413282632339022678d80131f81009e2ef85dd0e55005600a8027010717742c9804999c23c22013c0150bbe164c7848027045a38e4024807303b6020a039c0890b0a15dc66e40498b263c242ef8049022e334a024c22d1c72086c2f085931e121edc13a86230c4205fc04c87690e5e45f40398e8d118a2d641938091075a08cc1f34027802a17842c98f090f6e09d473c80270092338c66f85e51c7501262ef8049022f28dc66a40498bc21edc0bf80990ed21cbc46280910092157c0bf80990ed21cbc29581d51d1a0c9c8be81f314e9024661c91d9186d012645c8972804f177c01385850aee33740bf80990ed21cbc7d689b2804f177c0448027082a0122044c15b19b101262f3817f0a1a02643b3863d054a4372013ccbb0afe32e200ac013002a09543e987db0fa216147844015804e00542de85c50bba012404481cd0f5e099416b83628113009c0a081490092009c00a84510b7a17142ee85c303f611d43bc87af233a0b840484049804e004c413813900920c140d181fb0111012601381390b7a170c0a981fb08f5009e00a80130bbe17742f080270092078c0ab800d1a5e045c71c80390aca063402189dd0926386430681f882af01242ef801303c617741fb85a10d6101260098a12804f004c2e28015233a09948a282d91f8100560098027002a098c103801b005e12a42ef85e1001a0d7c76b8d2f21fe0e34773402784c606ec076802704160a44056914e802b098c009820b040622b2006c00d002a36c4570400d802a47d400a800d1e5a2b82006c00d155a01240068c0f0be200548c58481001a2ffc60790eb17f60b8c68f404996f200364808049001a28540ab87e915c1055e16e80148093003400a853f1616164c3728b070ee60b6c0ba804924422dec0e581ac80930b7475b400d8a7e00342c986e502ae01242a2415782ea00547ac801502ea48840ab800d160e2c2c0d680152316120429f86e5160e2c2c0f08bfd0a2230020f0cb070a26141c4d041ad96f62dcc5ba8d1916d9055e29f800d0dca2c1c5858175002a2abc0e58aa702ae48845558d191551055e73f83ae801b2c2c00a81ad1552003426c84dd16762aaa006c01502ea28540d68aa9161607842c2853f004a2c0c28681570bda3a0458e83b3001a451c55341ad961607842c280150a7e28544d08025160605d40ab81f10e660c440d6828b16e6488426e8b7483c3005429f8a1513420094581817502ae2abc5fe81f10622348c5f384150995072e5838b0b142a129c07c8b02836314fc1de417595c200548c584bd002a187431281750e8615cc2034175948e00540ba8b07004a2c0c312861d0e8610fc0f18cc082eb2c2c0ba8b030c3a18944a98a1482eb26840ed8890802b0054584817502fe02643b4872f182a1c3c724401582ea00545844175960a2c2450a8b0315c2030c58382c7161504c624981f4825f2bb42228aed15ca14a4571412b90aa430c625411f82a60062084c373040103be0f1812e81d303d408440cd847204ca047c7a3026501a684f83da80bf099c074405380862882012c025016e023a012c053225636b401291d105be18542e485690a6a171c0f0805f06b6451c05b907f00cf11b4095866112ad017e00e91591926294c55040539426009605b85df018600940dc85cf0b9214644a98d690c2a03bc16e8efd00a61bec90b853305ea01a425040538ae214f425184a70d02047c5504025837202dc77081fd23ea44ac2b884a70186072c25184f105ee06c41158e6900ce16fc6a9805301de03340988025194215d419391570b5209140ba8ae7133e2b94241846700be1adc5a18f71098a3caa098c0c305ee072c4428ad514762b9c2418ae4819b0334098888480a716fc0294067a3ea44ac25f806700a7129c05b8053094107f621e8d3483b3146c251857105d200c408f853c839702dc14c41b9818623fa0c4c099145d05a6706888b003602cc02840c387721fa416f816924e209b4061828b0f2a15c42ef81630ef608d40fe862703120f7468e90f303b106262b880c3094602dc22a4169818615c41458245016e177c1eb83490e3d030e3ca8571110a100c93883f701861d3c3ae8d050eda09cc17e915102d2146477b857b0f1a1a6a061d27109463c1418d40538ad2014c05f85df0c4e02dc3e740698ad2014c10681cb132602dc29e853524d6173c2e48615224e01a40a584d722563c940d884f115c22b9c577839906d616a40c48f6b1be6030c49190390372412a106c1cb0ad2264c05b912b09e2422c35183250b5242320e5c0b721fe294c15940698ad2254c3d4806883671a7404c4197a11613f47fc40699f8216b2029c58b228214f201ec4230439003e01e800f00d200f40cb8053001e02643b4925b0ee2135c253856f0bbe285450c8a1b1d764444515810b064e35dc79181b30819014e0cb800f007a177c04c876924b61dc402e805315f22c345878ebb0216285c5718571163635dc2068c491c3a066c1e7405381321da4360805d03aa065c007803d24b6181c10682ab00a6058c0e54053842e042c04c876900ba1dc4357876f0c92496c10c87ff15c2067c16c840d12be)) (q (ReplayFast.packedGroup 6 0xde00485df0c42070401b401580123a52002c0050012020c03d838900820e741d180151dae34bc74a8e391dce01e432786f500b211443c287750a7e0fc439f8f0880b301ec1c480411a5e00141d1801500123a5471c80790c9e1bd40418231073a3b9c1d18ed7061a0e2478183ef06da117c6e0814b1d65010677d8d2f00f60014020805900b501e6109845c80b70e240048e951c720eac773821301c600e403c864f0dea3f948738ef280b30104697807b0712020c0028009072e3a5471c80150426038c03c864f0ca20de48d9921b03ee397c02d8e79010e087c02c8f090ac23bca02dc26f001218840e4805b01d60924113405b812a301c3fc86ff1e06370422b8de880b3002474a8e4d25560f2406f8d60808334bc03d83890106001400486230c4214fc02c839725123a5471c80150426038c03c86510caa19dc33d805b063a02f4779801d061601043be843306720f241e58d6101d602cc6ad88970f92090a020cef30bc236cc0208d6102e638646f48371030a3c0c78e81a30f4d016e03d8389000a01641cb80151a5e38e40048e950426038c03c86570d7a14fc041805b25a2397a02dc26f04160afc45640599a5e01ec1c480050012188c3108e951c720eac773821301c600e404484510206213c3be8ef300b2016a044c07b0756001471c853f010601241fa80b111461cfc187407b800a02246978e391df600b403d4089801a020c00280090c46177c2f086211a5e018474a8e390426038c01c8089074a3b5c3208879012200a412b853f00123a5432786512366486c0fb80df1cbe3584137854d01d64aa478480d71de6094c0c18acc8123002474a888d1b6a43fc6b2846f1e0600bc7798e0111460fac0b58e5e8113002474a82130bbe17841ac83e107921b8c6b040839a5e020c0048e951d8a09442b34083800a38e203dc00d0012177c2f08391071e3b2c743835907c2084c1e486e31aad01de00685e102622922016c6230c42003408384f3005a114402c81030ef9011e00480e301b6353200ac0891a36011c6814005804e01dc1c480090c46177c3108005251234bc74a803b002a1df48728e5f00f6195c35e80091d2a177c8728e5f049e0844071827a802b01dc002839d1df6040c2288eb30bbe005415b8e98802b00241ce8efb251234bc74a80e3071214fc31780f5002a3702002c07707123acc31186211a5e0eac0a8877d000a052c6e0403797e2078a002c005055a096c70c40059dce00dc002879f1cbd00160048e9501c6491c327837901ea084400288af1e121cfc76240378b8216f483d8d0b0aad005601b85df0f46078c0048091055a0b140418e4b002a3a0a048c0090bba18841708091060e114415e81031cae13a47474083806e002415682c50106395c00a8e8e810710cc0414091801217741708223060d020e2f082d915c901de00683a7001a00242ef86211a5e3a54030810701c63bec0f182b721fe43f4228846908de3c0c6e0819500ee153472f821101060fac77992a91c660912041c24f013901de0ca80091d2a038c03086230b8216f43108f090aa6094c1f98083020a1df4881828080b7177c2f0831707aa0d82016c5df0bc20e5c389402780b600242ef85e10c42078c15b898b06c20f8402840158422093c0d0807a8027278c19a89d68013009c00480150026191c697816d0762024441840158026009c00a85c10b7a00b48b58d2f003a43e2016c9310013004c013800d002a002469780ed2282021476b801d07063b9c1c591eb1df5002600980270b8216f42a9907b1a5e03b4042801d0011004e08b8647004e00542ef85c10b7a03c487e8385005e00b420580130b52154c13186651f821684056402d8bc2005401385dd001a045c80181071df613041c280f10c8e17042de83f9005a0a546ce8076805b177c08b8027002a43f415b85dd0b1e17840069003020e3bec26083f91c72188c31083cd046639e40db8e1901c21414781818b1de60fac044830b003a00b4030892d02421df473c8eb30296370407a80f3023a023412585971e11045e013800d002a188c2ef85dd0bc218841d2835907c20f246b08ee71d660e3c77d84c10a0a13ec0a88f031c324a9c3be410787223b5a044c03b007238ba013c647004d020e02b812c8093177c2ee85e113b2125c0ed89db1931009e0788049011204d401380130506020c2cb907a8093022404885c10b7a17740138013052e099c03b804881130e2400a86230c42022415683b11d66045c0a98151029634bc70c81670ef90226078808907fe03ec2ef862300860fd440f85a10f360674066817d1219022604481570801022600a85e1138e177c0bf89db0112446a056c2d9020e0a24056830482af177c75982d902fe2d1209ac015026a024c1ce8efa826b177409a8013145104d609a80270506165c78485dd02732dac5b3857916c504d62ee8af4822f0b2477d40898bbe17740d24015802a0ec404441078bbe17740f18134802b177c09c81e3022e041c04480150bba17842e181571c7215942d0804314aa056c7f683f509b210bc24890e282b700342498efa82af129425485a4827304e40448647002a170c71087e4827302241448647020e1f946b7840e822f022408b80430bbe2d5a08bc5dd16d5041e759801301120a3c3238287002a035c09c81830bbe078c22886230bc2) (q (ReplayFast.packedGroup 6 0x101a00bc007005200ec016801b002e00741ab81df00ae074c32189c7122e182c3b390cf0c0e002c049851f144e238c53f8892800f001401680070ae213540e782250c4d001e02284d50052046c6e6817b0dba001a022c02d001a16bc2538a2b008a287a014c02d00ba1fc4016805d0052129c01d800d008e1574098860f0ed228643b886af0ede1924349925b086a16c45158a1f144e453436a859f0b460e4c6e984e50b0603940c84047800a01742b78c490ba2171c2e785d302e202d2014c02d00ba1fc4016805d001a00a4249856f0a7a0c9c307876924b64a040054029801a00b402e802902621a8446c40298076252c016800d007601742b7853d064e00a404b894c8053252456e860b0ece44d43b786930ed2496c02e849312ee23ec4bd88c7053a238c3508969222210d421d80290832105c087839503ae083c0b2403b805a00ec303816311a100ee01686070186091a016c17f15da014c016804312e2003401d8045a4be002a01dc03b005a010c4b2402d80862d5c006803b005a023c02381310089011e33380a1080d0116006803b22761da492d802d008600dc6178b1f05aa002a016c0051b0e00b405f8d68807704ec01d804109a20114085895f026e03340548309060e0b8c05d848101ce0b442054045827600ec93387690d8201040218a8906463d92020c00509a215cc0628d69015e149c627925503ca184a01dc04316ad00de53f800a805b053402580c90109002e57480410016462c240802d1b5a256c8758b1f18860b8c39b8b42805b00b4022800b12b62794020803b006e00345a184f513d500b6020803b001600b401b800d1592256c56084f516850116022800b005a256c16f8e6f03622cba022c03b006e0034197842b0792002c01691430e0e0b7c324830904ea01141ac8047051639bc0f182cd01b226348094047808200ec1e48037080d0116005802d004a39bc166902d03e2168c65a404180160f94484403b80762c440058909005a00dc16f90eb03d201b436c81730a4d00ee00582df0fd2287201bc00b0252002c8e8800b006e11645a18ba315ca00ec5d884830022002c0128bb9168615e45db403b801600dc4848fe30b8e034451940378016474401d80371532002c48484bf1dfa16fc4e085cb176a34d42a784ca807709840054037801647445d9402da3ea002a013c08123ed002e5748b411686009c021800b03662cfc5a0802700860ee4016400b806e2d04013804301321da43978909007604cc0ea8e49197232cc616800b076a314a01dc03b1682009c02180990ed245f43978b430bca24240d58b3c80772d040168026806f2d040138b43121200b459e804301321da43978e4901f20c8a016c04301321da4397898d1c922992014c5e50c161d9c86785810ee21abc89a876f0c921da436084951eca167c71d914d0a02160c31484df01d213e2013cb39143a2d045a192670ede1924013919b1679009e0618b3e802b0ccc006400983be07742b888991c8e16ca002c0051d6605340138015001200143118621073e3b9c6e0825f0ef9009e6268004802b00148ab8eb3000a053400680090c46177c2ee85e10c423b5c3be838b002a040c7738ad108a227241e64015891a040a004ceb3000a054c77d40058012009c00a800507fe1d92004c0050012009c1ff85c5005200547808307080100a600280090c4216b4138928d002a15d426c80090c4200dc1218e390bbe17742b2876b0319009e013803b1a5e00141fc8028804f009c0168d2e807716f401384810bc217745f085c3002a0034697838f007600b423d403b808217842ee8be108e636140a18ea2804f34bc00a802724da3bea013c027005300342ef85e106b20e92013c00d074a0f2401483e11aae1b8c0048e870426009c7184029800a0fe42ee85e10bbe188431180291df60054260846b000a00241fe83d507c2011c2d68e951b823bcc13e83e91d8a09440c9808b004e38e200ac0050bbe16f42f085c31a5e0114006803b002a11d43ce835907f2081200ac03b008a003469780050bbe178400a83f906b2012200ac03b008a003469780150093041c77d4015802a00ec0228d2f0012177c2f0835907c20c5484f8069009201dc2208d5c80773c0c0228eb3000a002431185df0bba178401d83590dd20f541f083f9098205440a58451030205bc02c8e8b1b461ce46ea4059808a17842ef803b1d66170c2de85dd000a0d641fc86b3062a427c1f081511a5e246c26084510296011c1e48f031c32062c02480750dc6193c69c8f7906f20a02024c2131c7100ee0228d2f000a3b5c01d85e10bbe00341fc838d0012188400a85ad1dce190410882131cbe1d6c71c403b808a34bc7598ed70bba1784260814b08a2054470c8059081203ac070803b0c4618843be8dc10092358202cceb302a2188c310877d1e06062c02285dd0bc213042288eb3029634bc02c8df70c9e0de41408dc080b33acc0a58dc1079201142ee85e109821144932867923ce486c6058d6100120f6474a8f03031634bc07080610422084c71c85df253611e471f8e5307d6339a024c78724c901167598d2f00923c0c1d1839d0712052c0a886230c423b9c76b8dc10efa0fbc22f8044809300142e185bd00b211d477d83ff0756009c0248e3880b33c0c6978e1925120dc477d40418bba17845f084510205) (ReplayFast.packedGroup 6 0x6c0178013058e2d4a017c01b16ad004e00d8aed0036004c0008a20802700d400983b9005d004e00d80fb0516002c1838b5705c6004a01ac01b144100be00d8aec8047006c4d688b7004600bc01a8491134900d60118037136d00be6b380230c0e0034001849501321dbc3b886490d5e1ec43d680ff033e26ca016c8a90015008e4cf8983116e000414c401b82fe02643b4872f0046006c02087e0803705fc04c8769005a00d426a8043005e1ecc085801b047e0602017c1d5005e2bc40bf80990ed21cbc01c802d241e3a348fc800c8087010c2e883210059006e021802d084213540bf80990ed2498c397800b082200e47248531064e0cc43d9800d021612b40178ae71782136c00d404382fe008c02b87e1005a046c022802d0046015c3f0804301321da43978f11064e3a3408c4057808602643b4872f005a07542988327222a23fa022c0990ed21cbc2988327005a392402187b3173e249a021c0990ed21cbc016802302660754298832700863c4408587b2808702643b4872f004604cc020c1d5077d00e60228039008500fe0048d22805b05fc04c87690e5e496c016803f008201160118ae2808300b404c876924b61cbc01c803f884a0aa41ba4039804604cc01180990ed21cbc0ea863a805f008c099402d81321dbc324802d03d62c92016c02d01321da492d802f001a002c41e8ae4805f0ffc011802d0a4a04ba016c3b90069008e0bf80990ed200bc08587b303b600d40168023134e00e4017810b02fe02643b4850f0f66002c3b385e90836010201cc17f01321da4017810b00721eca017c17f01321da4397802f03b600fc01781db005a03044d8850f03b605fc01a8023134e10440bf80990ece17a4020c2a50c7900be01a817f01321da4016861109a602bc0c080af09a61cbc2b9810b0f660754309802f230e0c9c7468038807f0c9c74689b0805b05fc04c876924b600b4006800b107a45f4397803516462ca42f281ab120900b61fb817f005a02643b4872f007e01047908910808300b40bf80990ed21cbc01a85730a4a231c7248bf908c100fe016817f01321da439789b303b639244bb402d806a361c01a817f01321da4057810b0f66075401680468073076c4d84035806a284c02180990ed21cbc79e8e48806b284c02182d909c214940f1901680672b9419a8ae280631374005401f865e0032009cf0d05310026000861d0c3e002c00f80090cfa090c1e7830706122b3c3b28d6302f605343704009803e00b405780090c3e004c0bd801f005a18742e785c70ba200040a689c902820c148e885370062325c73181a51d6100c600f802d015e18742e789c90a6e187c009817b029a0c1417191d1029e199c0a0810b0002171c2e882bb019a3ab48f08b55164e03dc0ac89d88027007c01680af0506173c30e85d1248a45d400489c923a2219429b803105b238a474e80131d4100c69269268805b187c30e861324aa05f200fc61f003e187c00083cf060e45943938765015e08d46b1802d05de061c1db838709da12bc5e991cd00ca378c958402d8c3e0c1c393823500020f3c3b283090f560b8c6e6800b0b8e18742e88f75028e0534731817b02be4954926847d17e2017c06180ab1e16338478a8f0d19e21ab4651401f8472066c0be40099ac618fa000c4d107ca133c0008031008200240d7802d05b20f3c15d80cd1ed900260188001099e01041ac84d109f63fec76c801f00121a443479231243600cc4af8f9101ba026c01f8035203213bc7b340339db22724022823d1ece406412b90588063000406184a701a6029420540018976208c26883f51c06000419380310ae2254c1bf85d10b9e174c3cb8d63016a3bdc8ee889d05d100c600084bb1046136426883f517be0ffc26783e51c06004c019817f011e04cc15b8dcd078200c40e381c10072494c31a85c705c6079c039855310ce335a01cc4d109b2002411d830705c6219c5ab401383aa04cc5aa81db002500ce5aa83bb146a2244531400187ea2f7c2688389099e13ec02d801f0d2248c402b807100021bbc063807d0012254c019803900b20d8401782b710963e0411e901080b30e2402c405789f6016c00f869123f612ec1e88bdf09a20ffc1c480691db2015c02c40698712455c87383971ed63dbc7f2853f06ca164c09e405b89760f4427d805b00d2455c79b406980ae3cba02dc3f50712133c26880010dde00244a980691ef6011411e82371fd23fcc02d8fee80d30e2437784d1059e0d847bf82b7047a08dc7f58ff51fe2016e126856680b33fec7b386ef018e3e4401c80452031015e0a68147073e3ea47e5908f1ff642645e6926f003d014e242800c809b15ac0044005800a028a025c0051da501260028328808f00146b44045800a1cc2014c0050bb5007648b909b121d001e003834722aa001c259918b0d9e174444d857311a5001e3bb800b23d20fd400391e91229006e8df84c8800f0a640378906800700a4001804d0b16001c042801b1c2e23fa00dc607055e0b82001c02d0596000a00bc1a9079900260028626800700ec20380fb000a12c4016802900360d142998017000e00ec006800919ca3eec05c83a10f9a102c2d980f122ce07140e083af06022fb40b08143220a1d840e18229071e000c79b401b800a003400d84cd09622b7c22385cb0ba21764384401b8076)))) (q (q (ReplayFast.packedGroup 6 0x32001c001000e002c0048035000a01ec00780570562000c2878067007d003614c8039005e019c0164009801200342b88056801b00d4009803b00ba000c000807b005e018c033805e8013002c16c8009000201ec01484f10046003c1d98d6320ed00260028601006a000403d84d3000e002428c8d01002e0a3400688cb0986029c207400d806a0b640008351000e01ec30b84f7001600a4838906d001a3d82004c00905b20192004c0011bfa0b6475a400580ae0014000800900ee004400389e70b32010400e801b0015007600e800900ae000400280770022001c6b1803c803b000400480570ae2324c000807b0179006e000807b09e200a400783c1216e0ecc0114011880e0b2c0004009805e01dc01b805b0006000403d801300c61e02000c0550012016402b8001006e167414c802f009e00e40338010801300c4085803700ae00bc00e8d87004600240018817001d002602b8059000200c4085801d021e0434017801b0532004c153807d004217c42b8845100b2002401b807900a2016c2bf81f10b3e141c3ab85150a2e1b340b24079806e01b403c800a80fb016416c82410032156a018c01300b2015c000801d053200bc018804f00c600e48998d968063015c01b802f003a00c40018159004603e40074031803601640008299001200dc03e803100b501f6028806d0be6002a018c57f0bda00c43a9407380e61c1a00fc01f00da4a0200bc017080d01ee8978e4100a901e626e91d306aa0c9c455805a80ef015c03ac00100a901ce34b91e48077076c001402d80de0042014c03b0052136c016400d871a0032038c36b001901be244800c80db123c00640698bea44a201ec345007900de01b805c80bf167c3a982f90ea901462b881d11c9d011602283a9023d01162a0912680872bbc5ee8ae2807f008c01086db007100de02c803580ae00162b6800500020a2c93883f9080a05a2002c0050516030c2b680550012011c183840901d6377402887a313fe1aa2002c00f24e20b4c06180030a1e1e54145856d00d20ffc93883f7080615d4036803f00120c1c171876d0f2200d41bd85ff0b9a11dc23f85d5057a001201ac00b0086017c02284c7006e042468f803480db15b4201927105160fdc0b44069880649c42c8879501ae0a2c441400380062d52033c0030271019600180ee80c7000c924405f8006121a02ec00316cd016e0018b5c80b3000c57a4057800628a202ac0031229013e0018a84808b000c62b404380061b22020c00319c100ee001911c8073000c59a4037800630ca01ac003188100be0018b6a805b000c652402980063342011c003163100860018a90803b000c593401b800620d2009c0031369003e5b18003805e006c009801d0006003c02a80990ece433c14c800b1456381c2ba91b724be003200ec0130036007401a8607004203fc06187cc8043002c0018013003600bc14c806f0042015403f8a2280432cbc599885b166d0076468800301321d9c867801b005e004c02a8067003a2442001c01b006a004c011860700060d2c003805d03aa008401680c3009e18140c487690ede1b043248029008225ec4ba804512f900a600484d5036a1efc31981150c1200a2016c0130036000c6b380130036000c01080350f7e0f140ff40218026006c001800700ba00bc15880430126008428f84f1096a42e2010c0130036359c001401b805e0a640118013005e00d401c802d0076008402b92670ede19248cd8023002600bc01a8039005a00ec02b92670ed2498c92d80210ae2030c01b8e4f1e9e22ac0498327001619b4642801a806f008c009802f006a00e4016803b00ae030c151803680af00840618b690ae2015c7278f4f1156024c193860f0ed21b4c92d825d23ca002a02bc607001a30143c590c904f209dc3b787670ee2192489a86af0a9613fc280818b034e1a54346809f02020bac03184f90fe9008602b80c315ba182c3b886af0ede19245b08021104a067a02bc0931c9e317201dca25007628aa021ce6703821bb201dc2c71456289c009802f004200b428c80390ad200ec67f91ab024e323c9338767219e002c26e8e070aea46dc0f6402d8086288c021802d0026129c4874043805a00e401a80130046015c06184a712260114488402d807200bc01a80130046010c0618299005a015e51281890ede1a6451583c7141500b652b8a73149a00b453b404383121dc4357876f0c920084021849100b6015c40e805880b72a3c416805a80af1dbc324917100ae2c5202dc1890ee21abc3b786490d32016402d819f16c1016e8b883c716d101660cf8b5a80af1dbc324859f03de15fc458404590b62e0447e40419226466c4884039806a0b640178041006a002c01c804504ea0c22022cd5f013100e614c8b6900722c92021cb250f6e167a020c013006a00bc02080c311a10106061860702c61c840058299144a286451588a9142d00e624880990ece433c3b4926324b60ab48968f0d1c0e1a2c6314035806a181c01780130072284c2538af715c60a64578864b005a2b9201cc035002606e4509403595e603ec04c876f0c922bdc8cd8af0805f00d40178917005e000457b4035945600be009802f016e244c488883711fe00be00980b7005e00045798001058e2bc2017c44b002602dc513401b96fa04aa009c01300362432009c01b16a2) (ReplayFast.packedGroup 5 0xe12002c0050afe0044007800d000a00bc00080130bda00d403880532152004c02980290126018c02b801507bd0046014805e801f00c4002853f0122023c051400d8136027a002c00503e200da002c00f053a0ab400280110026006400680348033005428680530839004600780050a1a0a742f6853f00f600d403885490e761d04329864d0572114c1c2803121510016007850d053a15fc2f6803f00560fdc00c92a10e5a0044009809d0b960012008c53f002100160438005088e0c9c8c14019806a106c005400f8afe0104000803e800703f4001400d8156000a004c0990005001e2418018800702cc0018039006e00240068007000600840078199028a05240188001004605e405d40239f1219fc91540098006008400180390086008c0498009006d010e006800f000d008e0038149000500666969110800f00340018039000e006405a8023080e010c4c1800105da348c02583590c823d740aa817708823e2a021c0b5000e008c20380010086011c0f192112455011e05a800700463e24021d2170415008e011801909ae001c0214023806e006405a8007017a0bb4023805d245500660018031000602d401188b7009a00040068019029e169491580bd8196082a00cc04d00320552011c00d004622dc4748905006a104c48784cb121902ee8168003017623bc47b8015023e41bc0888f88817707c4040404d8072000a021c2ed0099004600880428067004401940b98022230a012c011019d00060128000816f3af400040b59b4a0002059cd79000102c60088b70815f116400040ad9a260002055c011139502a60088a12814f004457b40a5837a0002051c011153d02869018000813f3bf4000409da292000204dc541000102663d58000812f16fc000409589720002049c4bd000102468938000811f17f4000408b8bf60002044c5f90001021e2598000810b00445c8408380222efa040c011124901fe0088ae280fb00445c4407980222e3203bc011178101d60088af080cf0044493406580222f3a031c0111539017e0088aa280bb0044149405b8022270a02cc0111471015e0088a9a80ab00445eb405180222f42027c011178d01160088a7c80830044576403f80222bca01ec01115dd00ee6f38000807312fc00040378022267a01ac01115cd00c625b8000805f44ac000402d80220bda015c129000100a68fa8000804737fc00040218956000200ec00500f6483418f401b802223fa00bc65d0001004e572801187a60002007c20b04120354015813e801b39bc00040098b4a48aa002c4d50009001e0228000800b057400040038c36000602c805700ea000c000807b006a)) (q (ReplayFast.packedGroup 4 0x7c40ed85f5053a143419b84311eca1d1c3d986bf00c21a94365873b042a01a415a82b902ca33b43f580e323ce064c0df83f101190016002801903b6132c676801d08621ecc39d4019802e1434007802b13d200ac00285f5053a194c3bf803507fe35d402d40178032005a00ec5590e7633b200cc29d0031006e26e91d28003000400740118b3a003e01880a7004200a400d80a9006e011400784a7004a1e7c01e800503e20072007c00d006e00fc0538021005200b40188299001e010415b804505ce004c008807f024a00cc0ac80230e3a3fea008c0a9014e004401f400f801a00a40228037002602a400d806b007a009415b80430006149c00784d9005d010e0068041024a01fc19a9082804b129c0124031813602da017c00d0082057c00981d50d56318c0054025801a077c2b88029115602b418a803b06b5008601f80a90042029c00d802501f201d2012c00d0042004c053807f102e01d2011c1db0d3d0086054801b0162029c020831320aa164c03a81d90af2044c81082a91f6d007682289e70b31001e0038017805e00d2008c01b004a01d407c8040801b00a4005800d002e02bc03d8035008200f420d803709960112006c0310122022400e800d00f600d405c806f2151003e0cb9086801b0a6431b801a800b14fc0068005005e) (q (ReplayFast.packedGroup 3 0x5c03e804f1f0e01da00bcd29218a02141d98054801f003400380410026001419a803b00f1002600280a1012a019404885c7002d001e003800f008201fc006800900260054052803522221c1c343832d006d00260028481012e002400bc0170092016200bc0050101001e0068041002600540028007010601f404b848100ee002c0399280800f00340208013002a005c0068013000e021200bc00d00260054005800d002601b400f87070d2e479400d8054800b00040028040801300241d74005801a004c00280290089001600b8039000a26dc28684cb03e2104c00c852d0e5a00d404581228033132c20984170832) (ReplayFast.packedGroup 2 0x1001a004c020803703b6001404480910902000c01d801500ce217c005400381520014044800700060242002c0050079001e008800d000e00ac01a80410012004c002800b001e005c03c8083004e014200bc00d005600d4009809709024444380925b0e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35098 : (runProg 6 (evenMask 217) (s35098,get4 s35098 0) p35098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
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
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h80 h84 h90 h93 h103 h104 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s35098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4374 u29 29) u93 93),(R Z7473 u80 80),(R u1 Z4 1)⟩,⟨Z958,(R (R Z5187 u84 84) u117 117),Z958,Z958⟩,⟨(R u104 Z2074 104),(R Z5689 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z3059 121),(R Z6314 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z182 76),Z4579,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u76 Z182 76)⟩,⟨(R Z1207 u32 32),(R (R Z5420 u29 29) u93 93),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,(R Z5791 u109 109),Z2242,Z2242⟩,⟨Z3430,Z6500,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4967 u14 14) u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5525 u29 29) u93 93),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5972 u80 80),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3707,Z6700,Z3707,Z3707⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5058 u22 22) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1814 u103 103),(R (R Z5597 u32 32) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2833,Z6136,Z2833,Z2833⟩,⟨Z3883,(R (R Z6957 u52 52) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4403 u29 29) u93 93),(R (R Z7566 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R (R Z5229 u22 22) u29 29) u93 93),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2112 121),Z5715,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),Z6352,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4666,Z7820,(R (R Z271 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),(R (R Z5439 u32 32) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,(R (R Z5813 u117 117) u127 127),Z2273,Z2273⟩,⟨Z3505,(R Z6540 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4984 u14 14) u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5546 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R (R Z6746 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1853,(R (R Z5616 u32 32) u127 127),Z1853,Z1853⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6188,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4102 u14 14),Z7127,(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4423 u32 32),(R (R Z7628 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R Z1123 u94 94),(R Z5248 u22 22),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2173,(R Z5752 u127 127),Z2173,Z2173⟩,⟨Z3325,Z6404,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4912 u14 14) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1373,(R Z5473 u109 109),Z1373,Z1373⟩,⟨Z2289,Z5841,Z2289,Z2289⟩,⟨Z3564,Z6588,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5011 u14 14) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1741,(R (R (R Z5564 u29 29) u93 93) u109 109),Z1741,Z1741⟩,⟨Z2625,(R Z6044 u80 80),Z2625,Z2625⟩,⟨Z3792,(R (R Z6804 u52 52) u116 116),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5634 u32 32) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2951 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7241,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,Z7717,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5279 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2210,Z5772,Z2210,Z2210⟩,⟨Z3376,(R (R Z6444 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4932 u14 14) u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5509 u29 29) u32 32) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2408,(R Z5864 u117 117),Z2408,Z2408⟩,⟨Z3642,Z6640,Z3642,Z3642⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5034 u14 14) u109 109),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1763,(R (R (R Z5581 u29 29) u93 93) u117 117),Z1763,Z1763⟩,⟨Z2735,(R (R Z6094 u52 52) u116 116),Z2735,Z2735⟩,⟨Z3837,(R Z6845 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5154 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1963 104),Z5663,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6268,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4319 u32 32),(R (R (R Z7360 u28 28) u52 52) u116 116),(R Z4319 u32 32),(R Z4319 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4383 u29 29) u93 93),Z7495,(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R Z5191 u84 84) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z5696,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6322 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4596,Z7793,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R (R Z5425 u29 29) u93 93),Z1222,Z1222⟩,⟨Z2247,(R (R Z5795 u109 109) u127 127),Z2247,Z2247⟩,⟨Z3446,Z6508,Z3446,Z3446⟩⟩,⟨⟨Z436,(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),Z436,Z436⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5530 u29 29) u93 93),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5980,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3713,(R (R Z6710 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5063 u22 22) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z5601 u32 32),Z1818,Z1818⟩,⟨Z2839,Z6154,Z2839,Z2839⟩,⟨Z3931,(R (R Z6990 u52 52) u116 116),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7593 u28 28),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5233 u22 22) u29 29) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2125 121),Z5723,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z6364 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z290,(R Z4696 u117 117),(R (R Z7828 u52 52) u116 116),Z290⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5446 u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u76 Z2277 76),(R Z5818 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3517,(R Z6548 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z516 u12 12),(R (R Z4988 u14 14) u32 32),(R Z516 u12 12),(R Z516 u12 12)⟩,⟨Z1714,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1714,Z1714⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6016,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3762,(R (R Z6762 u52 52) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R u104 Z1862 104),(R (R Z5621 u32 32) u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 Z2914 104),(R Z6196 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z4122 u22 22) u84 84),(R (R Z7150 u52 52) u116 116),(R (R Z4122 u22 22) u84 84),(R (R Z4122 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4440 u32 32) u109 109),(R (R Z7665 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R Z5256 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z5757 u117 117),Z2185,Z2185⟩,⟨Z3335,Z6416,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4918 u14 14) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,(R Z5481 u109 109),Z1377,Z1377⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5847 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,Z6600,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5017 u14 14) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1750,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1750,Z1750⟩,⟨(R Z2637 u52 52),Z6052,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3806,Z6812,Z3806,Z3806⟩⟩,⟨⟨(R u65 Z849 65),(R Z5127 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z5640 u32 32),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6234 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4194 u22 22),Z7261,(R Z4194 u22 22),(R Z4194 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4530,Z7729,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5292 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2220,Z5777,Z2220,Z2220⟩,⟨Z3385,(R Z6456 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2423,(R Z5869 u117 117),Z2423,Z2423⟩,⟨Z3649,(R (R Z6648 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨Z626,(R (R Z5038 u14 14) u117 117),Z626,Z626⟩,⟨Z1770,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1770,Z1770⟩,⟨(R u126 Z2809 126),Z6108,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3859,Z6866,Z3859,Z3859⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5163 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5669,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z6286 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4342,(R Z7403 u80 80),Z4342,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4388 u29 29) u93 93),(R (R Z7520 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z976,(R (R Z5221 u22 22) u127 127),Z976,Z976⟩,⟨Z2083,(R Z5702 u117 117),Z2083,Z2083⟩,⟨Z3107,(R Z6334 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4614,Z7802,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5429 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨Z3471,Z6520,Z3471,Z3471⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u1 Z1672 1),(R (R (R Z5534 u29 29) u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z5988,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3727,Z6720,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5067 u22 22) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R Z5607 u32 32) u127 127),Z1833,Z1833⟩,⟨Z2858,Z6166,Z2858,Z2858⟩,⟨(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R Z7014 u52 52) u116 116),(R (R (R Z4066 u14 14) u29 29) u93 93),(R (R (R Z4066 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4414 u29 29) u93 93),(R (R Z7603 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z5238 u22 22) u32 32),Z1103,Z1103⟩,⟨Z2145,Z5735,Z2145,Z2145⟩,⟨Z3317,Z6374,Z3317,Z3317⟩⟩,⟨⟨Z294,(R (R Z4717 u117 117) u127 127),(R (R Z7832 u52 52) u116 116),Z294⟩,⟨Z1358,(R Z5453 u127 127),Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R (R Z5827 u109 109) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3524,(R Z6560 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4994 u14 14) u109 109),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1724,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1724,Z1724⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6024 u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z6786 u80 80),Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨Z1876,(R (R Z5625 u32 32) u109 109),Z1876,Z1876⟩,⟨(R u57 Z2940 57),Z6204,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4136 u29 29) u84 84) u93 93),Z7162,(R (R (R Z4136 u29 29) u84 84) u93 93),(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4464 u32 32),(R (R Z7685 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R Z5267 u22 22) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R Z5761 u109 109),Z2189,Z2189⟩,⟨Z3352,Z6424,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1390,Z5488,Z1390,Z1390⟩,⟨(R u126 Z2390 126),(R Z5852 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3606,Z6614,Z3606,Z3606⟩⟩,⟨⟨(R u76 Z588 76),(R Z5022 u14 14),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1755,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1755,Z1755⟩,⟨(R Z2660 u116 116),(R Z6062 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,Z6823,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R Z5142 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5646 u32 32) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6244,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4236 u22 22),Z7277,(R Z4236 u22 22),(R Z4236 u22 22)⟩⟩⟩,⟨⟨⟨Z141,Z4555,(R Z7751 u28 28),Z141⟩,⟨(R u71 Z1174 71),(R (R Z5302 u22 22) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2226,(R Z5782 u127 127),Z2226,Z2226⟩,⟨Z3412,Z6472,Z3412,Z3412⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4957 u14 14),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1584,(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),Z1584,Z1584⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5956,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3663,Z6664,Z3663,Z3663⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5046 u14 14) u127 127),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1789,(R Z5589 u32 32),Z1789,Z1789⟩,⟨(R u126 Z2816 126),Z6116,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,Z6878,Z3863,Z3863⟩⟩,⟨⟨Z926,(R (R Z5169 u84 84) u109 109),Z926,Z926⟩,⟨(R u7 Z1996 7),Z5674,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6296 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4360,(R (R (R Z7432 u52 52) u80 80) u116 116),Z4360,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4396 u29 29) u93 93),(R (R Z7544 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5225 u22 22) u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),(R Z5707 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3121 u116 116),(R (R (R Z6342 u52 52) u80 80) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z247,(R (R Z4633 u109 109) u117 117),(R (R Z7813 u52 52) u116 116),Z247⟩,⟨(R Z1234 u84 84),(R (R Z5435 u32 32) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2269,Z5805,Z2269,Z2269⟩,⟨Z3498,Z6532,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4979 u14 14) u32 32),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1694 65),(R (R Z5540 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z5996,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R (R Z6729 u52 52) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1846,(R Z5611 u32 32),Z1846,Z1846⟩,⟨(R (R Z2876 u103 103) u127 127),Z6178,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨(R Z4082 u14 14),(R (R Z7032 u52 52) u116 116),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4419 u29 29) u93 93) u127 127),(R (R Z7616 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5242 u22 22) u32 32),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5746 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3321,(R (R Z6394 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z298,(R (R (R Z4908 u14 14) u32 32) u84 84),(R (R Z7849 u52 52) u116 116),Z298⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R (R Z5832 u109 109) u117 117),Z2285,Z2285⟩,⟨Z3547,Z6572,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z526 76),(R Z5000 u14 14),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1734,(R (R (R Z5560 u29 29) u93 93) u109 109),Z1734,Z1734⟩,⟨(R Z2610 u116 116),Z6034,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3784,Z6793,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5115 u32 32) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R (R Z5629 u32 32) u109 109),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6218,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4162 u84 84),(R (R (R Z7200 u52 52) u80 80) u116 116),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4474,(R (R Z7710 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z5274 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R (R Z5767 u109 109) u127 127),Z2198,Z2198⟩,⟨Z3359,Z6436,Z3359,Z3359⟩⟩,⟨⟨Z334,(R (R Z4927 u14 14) u22 22),Z334,Z334⟩,⟨(R u76 Z1426 76),(R Z5495 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2401,(R Z5857 u117 117),Z2401,Z2401⟩,⟨Z3613,(R (R Z6624 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5029 u14 14) u109 109),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1759,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1759,Z1759⟩,⟨(R Z2664 u116 116),Z6076,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3829,Z6835,Z3829,Z3829⟩⟩,⟨⟨(R u26 Z878 26),(R Z5148 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u104 Z1954 104),(R Z5650 u32 32),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),(R Z6254 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4248 u22 22),Z7289,(R Z4248 u22 22),(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨Z164,Z4566,(R (R (R Z7757 u28 28) u52 52) u116 116),Z164⟩,⟨Z1201,(R (R Z5308 u22 22) u117 117),Z1201,Z1201⟩,⟨Z2238,Z5786,Z2238,Z2238⟩,⟨Z3424,(R (R Z6486 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R Z4961 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5521 u29 29) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5964,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3671,Z6692,Z3671,Z3671⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5052 u14 14) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1794,(R Z5593 u32 32),Z1794,Z1794⟩,⟨Z2827,Z6124,Z2827,Z2827⟩,⟨Z3875,(R (R Z6899 u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨Z941,(R Z5176 u84 84),Z941,Z941⟩,⟨(R u104 Z2070 104),(R Z5679 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3046 121),(R Z6304 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R (R Z4369 u29 29) u32 32) u93 93),(R (R (R Z7459 u52 52) u80 80) u116 116),(R (R (R Z4369 u29 29) u32 32) u93 93),(R (R (R Z4369 u29 29) u32 32) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4375 u29 29) u93 93),(R Z7483 u80 80),(R u1 Z5 1)⟩,⟨Z961,(R (R Z5188 u84 84) u117 117),Z961,Z961⟩,⟨(R u104 Z2075 104),Z5690,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z3060 121),(R Z6316 u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z185 76),Z4582,(R (R Z7774 u52 52) u116 116),(R u76 Z185 76)⟩,⟨Z1210,(R (R Z5421 u29 29) u93 93),Z1210,Z1210⟩,⟨Z2243,(R (R Z5792 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3441,Z6502,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4968 u14 14) u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5526 u29 29) u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u104 Z2482 104),Z5974,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3708,(R (R Z6702 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z705,(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),Z705,Z705⟩,⟨Z1815,(R Z5598 u32 32),Z1815,Z1815⟩,⟨Z2834,Z6138,Z2834,Z2834⟩,⟨Z3884,Z6964,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4404 u29 29) u93 93),Z7582,(R u65 Z27 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5230 u22 22) u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2117 121),(R Z5716 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6356,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4670 u127 127),(R (R Z7821 u52 52) u116 116),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5440 u32 32),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2274,(R Z5815 u127 127),Z2274,Z2274⟩,⟨Z3506,(R Z6542 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z493,(R (R Z4985 u14 14) u32 32),Z493,Z493⟩,⟨(R u65 Z1704 65),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z6006,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3758,Z6750,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1855 104),(R (R Z5617 u32 32) u109 109),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6190,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4114 u14 14),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4425 u32 32),(R (R Z7630 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R Z1124 u94 94),(R Z5249 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R Z5753 u109 109),Z2177,Z2177⟩,⟨Z3326,Z6408,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1374,Z5475,Z1374,Z1374⟩,⟨Z2306,(R Z5842 u127 127),Z2306,Z2306⟩,⟨Z3568,Z6592,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z575 76),(R Z5012 u14 14),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1744,(R (R (R (R Z5565 u29 29) u93 93) u109 109) u127 127),Z1744,Z1744⟩,⟨Z2632,Z6046,Z2632,Z2632⟩,⟨Z3801,Z6805,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5120 u32 32) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5635 u32 32),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4180 u84 84),(R Z7254 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4506,Z7719,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5284 u22 22) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R Z5773 u127 127),Z2212,Z2212⟩,⟨Z3378,Z6448,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,(R (R (R Z5510 u29 29) u32 32) u93 93),Z1553,Z1553⟩,⟨Z2409,(R (R Z5865 u117 117) u127 127),Z2409,Z2409⟩,⟨Z3644,Z6642,Z3644,Z3644⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5035 u14 14) u109 109) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1764,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),Z6100,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3840,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3840,Z3840⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5155 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),Z5665,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3018,Z6272,Z3018,Z3018⟩,⟨Z4322,Z7370,Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4384 u29 29) u93 93),Z7497,(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5208 u22 22) u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5698 u117 117),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6324 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4602,(R (R Z7794 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,(R (R Z5426 u29 29) u93 93),Z1223,Z1223⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,⟨Z3447,Z6510,Z3447,Z3447⟩⟩,⟨⟨Z440,(R (R (R Z4972 u14 14) u29 29) u93 93),Z440,Z440⟩,⟨Z1659,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1659,Z1659⟩,⟨Z2507,Z5982,Z2507,Z2507⟩,⟨Z3716,(R (R Z6712 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5064 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,(R Z5602 u32 32),Z1820,Z1820⟩,⟨Z2842,Z6158,Z2842,Z2842⟩,⟨Z3935,(R Z6993 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5234 u22 22) u29 29) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2136,(R Z5724 u127 127),Z2136,Z2136⟩,⟨(R (R Z3232 u61 61) u64 64),Z6366,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z291,Z4700,Z7829,Z291⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5447,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u76 Z2278 76),(R (R Z5819 u109 109) u117 117),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,(R Z6554 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4989 u14 14) u32 32),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1715,(R (R (R Z5551 u29 29) u93 93) u109 109),Z1715,Z1715⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6018,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z6775,Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R (R Z781 u12 12) u14 14) u32 32),(R (R (R Z781 u12 12) u14 14) u32 32)⟩,⟨(R Z1868 u116 116),(R Z5622 u32 32),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u104 Z2920 104),Z6198,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R (R Z4123 u22 22) u84 84),Z7154,(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4442 u32 32),(R (R Z7671 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z1129,(R Z5258 u22 22),Z1129,Z1129⟩,⟨Z2186,Z5758,Z2186,Z2186⟩,⟨Z3337,Z6418,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4919 u14 14) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,(R Z5482 u109 109),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5849 u117 117) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,Z6602,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z582 76),(R Z5018 u14 14),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1752,(R (R Z5569 u29 29) u93 93),Z1752,Z1752⟩,⟨Z2655,Z6056,Z2655,Z2655⟩,⟨Z3821,Z6814,Z3821,Z3821⟩⟩,⟨⟨(R u65 Z851 65),(R Z5128 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5642 u32 32) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6236 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4199 u22 22) u29 29) u93 93),(R (R Z7270 u52 52) u116 116),(R (R (R Z4199 u22 22) u29 29) u93 93),(R (R (R Z4199 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4539 u117 117),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5296 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,(R Z5778 u127 127),Z2222,Z2222⟩,⟨Z3386,Z6460,Z3386,Z3386⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4954 u14 14),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R (R Z5514 u29 29) u32 32) u93 93),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2425,(R (R Z5871 u117 117) u127 127),Z2425,Z2425⟩,⟨Z3651,Z6652,Z3651,Z3651⟩⟩,⟨⟨(R Z646 u93 93),(R Z5040 u14 14),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1773,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1773,Z1773⟩,⟨(R u126 Z2812 126),(R Z6110 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3860,(R (R Z6867 u52 52) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z917,(R (R Z5165 u84 84) u109 109),Z917,Z917⟩,⟨(R u7 Z1992 7),Z5670,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R (R Z6288 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4346,(R (R (R Z7409 u52 52) u80 80) u116 116),Z4346,Z4346⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4391 u29 29) u93 93) u109 109),(R Z7523 u28 28),(R u1 Z18 1)⟩,⟨Z982,(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),Z982,Z982⟩,⟨(R u57 Z2086 57),(R Z5703 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6336 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4618 u127 127),Z7804,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1230 u84 84),(R (R (R Z5430 u29 29) u93 93) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2256,Z5800,Z2256,Z2256⟩,⟨Z3472,Z6524,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1674 1),(R (R Z5535 u29 29) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3732,Z6723,Z3732,Z3732⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5068 u22 22) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5608 u32 32),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6172,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z4067 u14 14) u29 29) u93 93),Z7018,(R (R (R Z4067 u14 14) u29 29) u93 93),(R (R (R Z4067 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4415 u29 29) u93 93),Z7609,Z35⟩,⟨Z1105,(R (R (R Z5239 u22 22) u32 32) u109 109),Z1105,Z1105⟩,⟨Z2151,Z5736,Z2151,Z2151⟩,⟨Z3318,Z6380,Z3318,Z3318⟩⟩,⟨⟨Z295,(R Z4730 u127 127),(R (R Z7838 u52 52) u116 116),Z295⟩,⟨Z1359,(R Z5460 u117 117),Z1359,Z1359⟩,⟨Z2282,(R (R Z5828 u109 109) u117 117),Z2282,Z2282⟩,⟨Z3525,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z522 76),(R Z4995 u14 14),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1726,(R (R Z5556 u29 29) u93 93),Z1726,Z1726⟩,⟨Z2596,Z6026,Z2596,Z2596⟩,⟨Z3780,(R Z6787 u80 80),Z3780,Z3780⟩⟩,⟨⟨Z811,(R (R (R Z5112 u29 29) u84 84) u93 93),Z811,Z811⟩,⟨Z1879,(R (R Z5626 u32 32) u109 109),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6206,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4142 u84 84),(R (R Z7168 u52 52) u116 116),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4466 u32 32) u127 127),(R Z7693 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R Z5270 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2193,(R (R Z5764 u109 109) u117 117),Z2193,Z2193⟩,⟨Z3353,Z6426,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1391,(R Z5490 u117 117),Z1391,Z1391⟩,⟨(R u126 Z2391 126),(R Z5853 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3609,Z6616,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z592 76),(R Z5023 u14 14),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1756,(R (R Z5574 u29 29) u93 93),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z6068,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3826,(R (R Z6827 u52 52) u116 116),Z3826,Z3826⟩⟩,⟨⟨Z859,(R (R Z5144 u84 84) u117 117),Z859,Z859⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5647 u32 32) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6248,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4240 u22 22) u117 117),(R (R Z7281 u52 52) u116 116),(R (R Z4240 u22 22) u117 117),(R (R Z4240 u22 22) u117 117)⟩⟩⟩,⟨⟨⟨Z157,Z4556,(R (R (R Z7752 u28 28) u52 52) u116 116),Z157⟩,⟨(R u71 Z1175 71),(R (R Z5303 u22 22) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,(R Z5783 u117 117),Z2233,Z2233⟩,⟨Z3413,Z6478,Z3413,Z3413⟩⟩,⟨⟨Z387,(R (R Z4958 u14 14) u109 109),Z387,Z387⟩,⟨Z1585,(R (R (R Z5518 u29 29) u32 32) u93 93),Z1585,Z1585⟩,⟨(R (R Z2449 u103 103) u109 109),Z5958,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3665,(R (R Z6666 u52 52) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z683,(R Z5048 u14 14),Z683,Z683⟩,⟨Z1790,(R (R Z5590 u32 32) u109 109),Z1790,Z1790⟩,⟨(R u126 Z2818 126),Z6118,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R (R Z6879 u52 52) u116 116),Z3864,Z3864⟩⟩,⟨⟨Z928,(R (R Z5170 u84 84) u109 109),Z928,Z928⟩,⟨(R u7 Z1997 7),(R Z5676 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6298 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4362,(R Z7436 u80 80),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4399 u29 29) u93 93),(R (R Z7555 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z5226 u22 22) u29 29) u93 93),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5708,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R (R Z6344 u52 52) u80 80) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4636 u109 109) u117 117),(R (R Z7815 u52 52) u116 116),(R (R Z268 u14 14) u22 22)⟩,⟨Z1235,(R Z5436 u32 32),Z1235,Z1235⟩,⟨Z2270,(R Z5806 u127 127),Z2270,Z2270⟩,⟨Z3500,(R Z6534 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4980 u14 14) u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1695 65),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z5998,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,Z6740,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5094 u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1848,(R Z5612 u32 32),Z1848,Z1848⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6180,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4086 u14 14),(R (R Z7034 u52 52) u116 116),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4420 u29 29) u93 93) u127 127),Z7619,(R u1 Z39 1)⟩,⟨Z1115,(R (R Z5244 u22 22) u32 32),Z1115,Z1115⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5748 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R (R Z6396 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4909 u14 14) u84 84),Z7850,(R u7 Z304 7)⟩,⟨Z1369,Z5467,Z1369,Z1369⟩,⟨(R u76 Z2286 76),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3548,Z6576,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5001 u14 14) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1735,(R (R (R Z5561 u29 29) u93 93) u109 109),Z1735,Z1735⟩,⟨Z2611,Z6036,Z2611,Z2611⟩,⟨Z3786,Z6799,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5116 u32 32) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,(R (R (R Z5631 u32 32) u109 109) u127 127),Z1894,Z1894⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6220,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4166 u84 84),Z7220,(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4478,Z7711,(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z5275 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z5768,Z2200,Z2200⟩,⟨Z3372,Z6438,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4929 u14 14) u22 22) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,(R Z5502 u127 127),Z1427,Z1427⟩,⟨Z2402,(R (R Z5859 u117 117) u127 127),Z2402,Z2402⟩,⟨Z3620,Z6628,Z3620,Z3620⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5031 u14 14) u109 109),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1760,(R (R Z5578 u29 29) u93 93),Z1760,Z1760⟩,⟨Z2665,Z6080,Z2665,Z2665⟩,⟨Z3830,(R (R Z6837 u52 52) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u26 Z879 26),(R Z5150 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1957,(R (R Z5651 u32 32) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2964 121),(R Z6256 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4252 u22 22) u127 127),(R (R Z7290 u52 52) u116 116),(R (R Z4252 u22 22) u127 127),(R (R Z4252 u22 22) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4570,(R Z7763 u28 28),(R Z165 u12 12)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5312 u22 22) u127 127),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2239,(R Z5787 u127 127),Z2239,Z2239⟩,⟨Z3425,(R (R Z6488 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4962 u14 14) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5522 u29 29) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,Z5966,Z2454,Z2454⟩,⟨Z3672,(R (R Z6694 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5053 u14 14) u117 117) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1799,(R (R Z5594 u32 32) u117 117),Z1799,Z1799⟩,⟨Z2828,Z6128,Z2828,Z2828⟩,⟨Z3880,(R Z6938 u80 80),Z3880,Z3880⟩⟩,⟨⟨Z942,(R (R Z5183 u84 84) u117 117),Z942,Z942⟩,⟨(R u104 Z2071 104),(R Z5682 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3047 121),(R Z6308 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R (R Z4370 u29 29) u32 32) u93 93),(R (R (R Z7466 u52 52) u80 80) u116 116),(R (R (R Z4370 u29 29) u32 32) u93 93),(R (R (R Z4370 u29 29) u32 32) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4379 u29 29) u93 93),(R (R (R Z7484 u52 52) u80 80) u116 116),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2076 104),Z5691,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3069 u127 127),(R Z6318 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4590 u109 109),(R (R Z7780 u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1212,(R (R (R Z5423 u29 29) u93 93) u109 109),Z1212,Z1212⟩,⟨Z2244,(R Z5793 u109 109),Z2244,Z2244⟩,⟨Z3443,Z6504,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u104 Z2485 104),Z5976,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3710,(R (R Z6704 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5061 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1816 u103 103),(R Z5599 u32 32),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2836,Z6142,Z2836,Z2836⟩,⟨Z3885,(R (R Z6969 u52 52) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4405 u29 29) u93 93) u117 117),Z7584,(R u65 Z28 65)⟩,⟨Z1050,(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),Z1050,Z1050⟩,⟨(R u121 Z2119 121),Z5718,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6360,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z287,Z4682,Z7822,Z287⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5442 u32 32) u127 127),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u76 Z2275 76),(R Z5816 u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3509,(R Z6544 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4986 u14 14) u32 32),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1706,(R (R Z5548 u29 29) u93 93),Z1706,Z1706⟩,⟨Z2560,Z6008,Z2560,Z2560⟩,⟨Z3759,Z6757,Z3759,Z3759⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5105 u29 29) u84 84) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u104 Z1857 104),(R Z5618 u32 32),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2907 104),Z6192,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R Z4116 u14 14),Z7145,(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4427 u32 32),(R (R Z7632 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z5251 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,Z5754,Z2180,Z2180⟩,⟨Z3328,(R Z6410 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4914 u14 14) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,Z5479,Z1375,Z1375⟩,⟨Z2310,Z5844,Z2310,Z2310⟩,⟨Z3569,(R (R Z6594 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z576 76),(R Z5015 u14 14),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1746,(R (R Z5566 u29 29) u93 93),Z1746,Z1746⟩,⟨Z2633,Z6048,Z2633,Z2633⟩,⟨Z3803,Z6810,Z3803,Z3803⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5636 u32 32),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),Z6230,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4182 u84 84),(R (R (R Z7255 u28 28) u52 52) u116 116),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4510 u127 127),Z7727,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2213,(R Z5775 u117 117),Z2213,Z2213⟩,⟨Z3382,Z6452,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4935 u14 14) u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1571,(R (R (R Z5511 u29 29) u32 32) u93 93),Z1571,Z1571⟩,⟨Z2411,Z5866,Z2411,Z2411⟩,⟨Z3645,Z6644,Z3645,Z3645⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5036 u14 14),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1765,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z6104,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,Z6857,Z3854,Z3854⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5157 u84 84) u109 109),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1966 104),Z5666,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3019 57),Z6278,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4330,Z7392,Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4386 u29 29) u93 93),(R (R Z7499 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z971,(R Z5213 u22 22),Z971,Z971⟩,⟨(R u104 (R Z2080 u103 103) 104),Z5699,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6326 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4603,(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1224,Z1224⟩,⟨Z2250,Z5797,Z2250,Z2250⟩,⟨Z3469,Z6512,Z3469,Z3469⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u1 Z1663 1),(R (R Z5532 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z5984,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3719,(R Z6716 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z5603 u32 32),Z1822,Z1822⟩,⟨Z2848,(R (R Z6162 u52 52) u116 116),Z2848,Z2848⟩,⟨(R Z4062 u14 14),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4409 u29 29) u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5236 u22 22) u32 32),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2138,(R (R Z5728 u109 109) u117 117),Z2138,Z2138⟩,⟨(R (R Z3233 u61 61) u64 64),Z6368,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z292,(R Z4706 u127 127),(R (R Z7830 u52 52) u116 116),Z292⟩,⟨Z1341,Z5449,Z1341,Z1341⟩,⟨Z2279,(R Z5820 u109 109),Z2279,Z2279⟩,⟨Z3521,(R Z6556 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4990 u14 14) u32 32) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1718,(R (R Z5552 u29 29) u93 93),Z1718,Z1718⟩,⟨(R (R Z2584 u52 52) u58 58),Z6020,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3775,(R Z6780 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5109 u29 29) u84 84) u93 93),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1871,(R Z5623 u32 32),Z1871,Z1871⟩,⟨(R (R Z2926 u116 116) u128 128),Z6200,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R (R Z4133 u29 29) u84 84) u93 93),(R (R Z7156 u52 52) u116 116),(R (R (R Z4133 u29 29) u84 84) u93 93),(R (R (R Z4133 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4450 u32 32),Z7674,(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z5263 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z5759,Z2187,Z2187⟩,⟨Z3339,Z6420,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R (R Z5484 u109 109) u117 117),Z1388,Z1388⟩,⟨(R u126 Z2386 126),Z5850,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,Z6604,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5020 u14 14) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1753,(R (R Z5570 u29 29) u93 93),Z1753,Z1753⟩,⟨Z2658,Z6058,Z2658,Z2658⟩,⟨Z3823,(R (R Z6816 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R Z5132 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5643 u32 32) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6240,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4200 u22 22) u29 29) u93 93),Z7274,(R (R (R Z4200 u22 22) u29 29) u93 93),(R (R (R Z4200 u22 22) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4548,(R Z7745 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5297 u22 22) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2223,(R Z5779 u117 117),Z2223,Z2223⟩,⟨Z3388,Z6464,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),(R Z4955 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1578 u32 32),(R (R (R Z5515 u29 29) u32 32) u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2427,(R Z5872 u127 127),Z2427,Z2427⟩,⟨Z3656,Z6658,Z3656,Z3656⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5041 u14 14) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1787,(R Z5587 u32 32),Z1787,Z1787⟩,⟨(R u126 Z2813 126),(R Z6112 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3861,Z6870,Z3861,Z3861⟩⟩,⟨⟨Z919,(R (R Z5166 u84 84) u109 109),Z919,Z919⟩,⟨(R u7 Z1993 7),(R Z5671 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z6292,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4350,(R (R (R Z7421 u52 52) u80 80) u116 116),Z4350,Z4350⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4392 u29 29) u93 93) u109 109),(R Z7527 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5223 u22 22) u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6338 u80 80),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4630 u109 109),(R (R Z7806 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5432 u32 32),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2259,(R Z5803 u117 117),Z2259,Z2259⟩,⟨Z3473,(R (R Z6526 u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1689 65),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),(R Z5992 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3733,Z6725,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5609 u32 32) u109 109),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6174 u80 80),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R Z7020 u52 52) u116 116),(R (R (R Z4068 u14 14) u29 29) u93 93),(R (R (R Z4068 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4416 u29 29) u93 93),(R (R Z7610 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z1108,(R (R Z5240 u22 22) u32 32),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),Z5741,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,Z6386,Z3319,Z3319⟩⟩,⟨⟨Z296,(R (R (R Z4904 u14 14) u22 22) u84 84),(R (R Z7840 u52 52) u116 116),Z296⟩,⟨(R Z1363 u28 28),Z5461,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2283 76),(R Z5829 u109 109),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3545,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z523 76),(R Z4997 u14 14),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1729,(R (R Z5557 u29 29) u93 93),Z1729,Z1729⟩,⟨(R Z2607 u116 116),Z6028,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3782,(R Z6790 u80 80),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R (R Z5627 u32 32) u109 109),Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6208,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4150 u84 84),(R (R Z7170 u52 52) u116 116),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4467 u32 32) u127 127),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z5271 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z5765 u109 109),Z2194,Z2194⟩,⟨Z3355,Z6428,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4925 u14 14) u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z5854,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3610,Z6620,Z3610,Z3610⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5027 u14 14),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1757,(R (R Z5575 u29 29) u93 93),Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z6072,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3827,Z6832,Z3827,Z3827⟩⟩,⟨⟨Z864,(R Z5145 u84 84),Z864,Z864⟩,⟨(R u104 Z1951 104),(R (R Z5648 u32 32) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6250,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4242 u22 22),Z7287,(R Z4242 u22 22),(R Z4242 u22 22)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4562,(R Z7755 u28 28),(R Z162 u12 12)⟩,⟨Z1182,(R Z5304 u22 22),Z1182,Z1182⟩,⟨Z2236,(R Z5784 u117 117),Z2236,Z2236⟩,⟨Z3415,Z6480,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),(R Z4959 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u93 93),(R (R (R Z5519 u29 29) u32 32) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z5960,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3666,(R (R Z6668 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z687,(R (R Z5050 u14 14) u127 127),Z687,Z687⟩,⟨Z1791,(R Z5591 u32 32),Z1791,Z1791⟩,⟨Z2825,Z6120,Z2825,Z2825⟩,⟨Z3866,(R (R Z6881 u52 52) u116 116),Z3866,Z3866⟩⟩,⟨⟨Z938,(R (R Z5174 u84 84) u117 117),Z938,Z938⟩,⟨(R u104 Z2067 104),Z5677,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z3033 57),(R Z6300 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4365 u127 127),(R (R (R Z7442 u52 52) u80 80) u116 116),(R Z4365 u127 127),(R Z4365 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4401 u29 29) u93 93),Z7561,(R u65 Z23 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R (R Z5227 u22 22) u29 29) u93 93) u109 109),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2100 57),Z5710,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3197 126),(R Z6346 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4646 u109 109) u127 127),(R (R Z7817 u52 52) u116 116),(R Z269 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5437 u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2271,(R Z5810 u127 127),Z2271,Z2271⟩,⟨Z3501,(R Z6536 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4982 u14 14) u32 32),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),(R (R Z5542 u29 29) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6000,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,Z6741,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5101 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1849 104),(R Z5614 u32 32),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2878,Z6182,Z2878,Z2878⟩,⟨(R Z4094 u14 14),Z7044,(R Z4094 u14 14),(R Z4094 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4421 u32 32),(R (R Z7621 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1118,(R (R (R Z5246 u22 22) u32 32) u127 127),Z1118,Z1118⟩,⟨Z2164,(R (R Z5749 u117 117) u127 127),Z2164,Z2164⟩,⟨Z3323,Z6400,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4910 u14 14) u84 84),(R (R Z7851 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1370,(R Z5469 u117 117),Z1370,Z1370⟩,⟨(R u76 Z2287 76),(R (R Z5836 u109 109) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,Z6580,Z3550,Z3550⟩⟩,⟨⟨Z535,(R Z5007 u14 14),Z535,Z535⟩,⟨Z1736,(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),Z1736,Z1736⟩,⟨(R Z2612 u116 116),Z6040,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3787,Z6800,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5117 u32 32) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,(R Z5632 u32 32),Z1895,Z1895⟩,⟨(R u121 Z2949 121),Z6222,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4170 u84 84),Z7223,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z87,Z4486,Z7714,Z87⟩,⟨(R u7 Z1148 7),(R (R Z5276 u22 22) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R Z5770 u117 117),Z2204,Z2204⟩,⟨Z3373,Z6440,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4930 u14 14) u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u76 Z1430 76),(R (R Z5505 u117 117) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2404,(R Z5861 u127 127),Z2404,Z2404⟩,⟨Z3632,Z6632,Z3632,Z3632⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5032 u14 14) u109 109) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1761,(R (R Z5579 u29 29) u93 93),Z1761,Z1761⟩,⟨Z2731,Z6086,Z2731,Z2731⟩,⟨Z3833,(R Z6840 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z897,(R Z5151 u84 84),Z897,Z897⟩,⟨(R u104 Z1961 104),(R Z5659 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6260,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4313 u29 29) u93 93),Z7291,(R (R Z4313 u29 29) u93 93),(R (R Z4313 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4575 u117 117),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z166 u12 12)⟩,⟨(R Z1205 u22 22),(R (R (R Z5418 u29 29) u32 32) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2240,(R Z5788 u127 127),Z2240,Z2240⟩,⟨Z3427,Z6492,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4965 u14 14) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5523 u29 29) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2461,Z5968,Z2461,Z2461⟩,⟨Z3675,(R (R Z6696 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5055 u14 14) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1805,(R Z5595 u32 32),Z1805,Z1805⟩,⟨Z2829,(R Z6130 u28 28),Z2829,Z2829⟩,⟨Z3881,(R Z6939 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z943,(R Z5184 u84 84),Z943,Z943⟩,⟨(R u104 Z2072 104),(R (R Z5683 u109 109) u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3048 121),(R (R Z6310 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R (R Z4371 u29 29) u32 32) u93 93),(R Z7467 u80 80),(R (R (R Z4371 u29 29) u32 32) u93 93),(R (R (R Z4371 u29 29) u32 32) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4380 u29 29) u93 93),(R Z7485 u80 80),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5190 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5692 u127 127),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3071,(R Z6320 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z194,Z4594,(R (R Z7792 u52 52) u116 116),Z194⟩,⟨Z1217,(R (R Z5424 u29 29) u93 93),Z1217,Z1217⟩,⟨Z2245,(R Z5794 u109 109),Z2245,Z2245⟩,⟨Z3445,Z6506,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5529 u29 29) u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u104 Z2491 104),Z5978,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3712,Z6708,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5062 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u103 103),(R (R Z5600 u32 32) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2837,Z6148,Z2837,Z2837⟩,⟨(R Z3899 u14 14),Z6984,(R Z3899 u14 14),(R Z3899 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4406 u29 29) u93 93) u117 117),(R (R Z7586 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R Z1070 u93 93),(R (R (R Z5232 u22 22) u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6362 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z289,Z4686,Z7827,Z289⟩,⟨(R u30 (R u26 Z1294 26) 30),Z5443,(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨Z2276,(R Z5817 u109 109),Z2276,Z2276⟩,⟨Z3512,(R Z6546 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4987 u14 14) u32 32) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,(R (R Z5549 u29 29) u93 93),Z1712,Z1712⟩,⟨Z2570,Z6014,Z2570,Z2570⟩,⟨Z3760,Z6761,Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z5106 u29 29) u84 84) u93 93),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1859,(R Z5619 u32 32),Z1859,Z1859⟩,⟨Z2908,(R Z6194 u28 28),Z2908,Z2908⟩,⟨(R (R Z4121 u22 22) u84 84),Z7148,(R (R Z4121 u22 22) u84 84),(R (R Z4121 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4434 u32 32),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R Z1127 u94 94),(R (R Z5254 u22 22) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,Z5755,Z2183,Z2183⟩,⟨Z3333,(R Z6412 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,(R Z5480 u127 127),Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,(R (R Z6596 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z580 76),(R Z5016 u14 14),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1749,(R (R Z5567 u29 29) u93 93),Z1749,Z1749⟩,⟨(R Z2635 u52 52),Z6050,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z6811,Z3805,Z3805⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5124 u32 32) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5637 u32 32) u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6232,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4186 u84 84) u127 127),Z7257,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4514,(R (R Z7728 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5291 u22 22) u109 109) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2217,Z5776,Z2217,Z2217⟩,⟨Z3384,(R Z6454 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4936 u14 14) u22 22) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1572,(R (R (R Z5512 u29 29) u32 32) u93 93),Z1572,Z1572⟩,⟨Z2413,(R Z5868 u127 127),Z2413,Z2413⟩,⟨Z3647,(R (R Z6646 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z625 u29 29),(R Z5037 u14 14),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1767,(R (R Z5584 u29 29) u93 93),Z1767,Z1767⟩,⟨(R (R Z2744 u54 54) u61 61),Z6106,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3858,(R (R Z6861 u52 52) u116 116),Z3858,Z3858⟩⟩,⟨⟨(R Z915 u90 90),(R Z5158 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1975,(R Z5668 u117 117),Z1975,Z1975⟩,⟨(R u57 Z3020 57),Z6284,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4334,(R (R Z7393 u52 52) u116 116),Z4334,Z4334⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4387 u29 29) u93 93),Z7518,(R u1 Z16 1)⟩,⟨Z973,(R Z5216 u22 22),Z973,Z973⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z5701 u127 127),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6328 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4610,(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,(R (R Z5428 u29 29) u93 93),Z1228,Z1228⟩,⟨Z2253,(R Z5798 u117 117),Z2253,Z2253⟩,⟨Z3470,Z6518,Z3470,Z3470⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1666 1),(R (R Z5533 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z5986,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3725,Z6718,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5066 u22 22) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z5605 u32 32),Z1827,Z1827⟩,⟨Z2849,(R (R Z6164 u52 52) u116 116),Z2849,Z2849⟩,⟨(R (R (R Z4065 u14 14) u29 29) u93 93),Z7009,(R (R (R Z4065 u14 14) u29 29) u93 93),(R (R (R Z4065 u14 14) u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4412 u29 29) u93 93),(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5237 u22 22) u32 32),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2140,Z5732,Z2140,Z2140⟩,⟨(R (R Z3234 u61 61) u64 64),Z6370,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z293,(R Z4707 u127 127),Z7831,Z293⟩,⟨Z1352,(R Z5450 u117 117),Z1352,Z1352⟩,⟨Z2280,(R Z5823 u109 109),Z2280,Z2280⟩,⟨Z3522,(R Z6558 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z519,(R Z4992 u14 14),Z519,Z519⟩,⟨Z1723,(R (R Z5554 u29 29) u93 93),Z1723,Z1723⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6022 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R Z6785 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5110 u29 29) u84 84) u93 93),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1873,(R (R Z5624 u32 32) u127 127),Z1873,Z1873⟩,⟨(R u57 Z2939 57),Z6202,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4134 u29 29) u84 84) u93 93),Z7157,(R (R (R Z4134 u29 29) u84 84) u93 93),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4453 u32 32) u117 117),Z7684,(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z5265 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R Z5760 u127 127),Z2188,Z2188⟩,⟨Z3351,Z6422,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4922 u14 14) u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1389,(R (R Z5487 u109 109) u127 127),Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R Z5851 u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3579,Z6608,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5021 u14 14) u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1754,(R (R (R Z5571 u29 29) u93 93) u127 127),Z1754,Z1754⟩,⟨Z2659,Z6060,Z2659,Z2659⟩,⟨Z3824,Z6818,Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5644 u32 32),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6242,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4221 u22 22) u109 109),(R (R Z7276 u52 52) u116 116),(R (R Z4221 u22 22) u109 109),(R (R Z4221 u22 22) u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4554,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5301 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2224,Z5780,Z2224,Z2224⟩,⟨Z3390,Z6468,Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4956 u14 14),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1579 u29 29),(R (R (R Z5516 u29 29) u32 32) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2434,Z5954,Z2434,Z2434⟩,⟨Z3661,Z6660,Z3661,Z3661⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5045 u14 14),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1788,(R Z5588 u32 32),Z1788,Z1788⟩,⟨(R u126 Z2815 126),Z6114,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3862,(R (R Z6872 u52 52) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z922,(R (R (R Z5168 u84 84) u109 109) u117 117),Z922,Z922⟩,⟨(R u7 Z1995 7),Z5673,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),(R Z6294 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4356 u117 117),(R Z7426 u80 80),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4394 u29 29) u93 93),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5224 u22 22) u29 29) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),(R Z5706 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3120 u128 128),(R Z6340 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4632 u109 109),Z7812,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1233 u84 84),(R Z5433 u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2264 u12 12),Z5804,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3477,(R (R Z6528 u52 52) u116 116),Z3477,Z3477⟩⟩,⟨⟨Z473,(R (R (R (R Z4978 u14 14) u29 29) u93 93) u127 127),Z473,Z473⟩,⟨(R u65 Z1692 65),(R (R Z5539 u29 29) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z5994,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3735,Z6728,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5071 u22 22) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1845 104),(R Z5610 u32 32),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6176 u80 80),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R (R Z4069 u14 14) u32 32),Z7031,(R (R Z4069 u14 14) u32 32),(R (R Z4069 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4418 u29 29) u93 93) u127 127),Z7614,(R u1 Z37 1)⟩,⟨Z1112,(R (R Z5241 u22 22) u32 32),Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),Z5744,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3320,Z6392,Z3320,Z3320⟩⟩,⟨⟨Z297,(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93),Z7841,Z297⟩,⟨(R Z1364 u28 28),(R Z5463 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2284 76),(R (R Z5831 u109 109) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3546,(R Z6568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4998 u14 14) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1732,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1732,Z1732⟩,⟨(R Z2608 u116 116),Z6030,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3783,(R (R (R Z6791 u52 52) u80 80) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,(R (R (R Z5628 u32 32) u109 109) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2946 57),Z6212,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4154 u84 84),(R (R Z7172 u52 52) u116 116),(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4470,Z7706,(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z5272 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z5766 u109 109),Z2196,Z2196⟩,⟨Z3357,Z6434,Z3357,Z3357⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4926 u14 14) u22 22),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1393,(R Z5493 u127 127),Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R Z5856 u127 127),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3611,(R (R Z6622 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5028 u14 14) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1758,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z6074,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3828,Z6833,Z3828,Z3828⟩⟩,⟨⟨(R u26 Z866 26),(R Z5146 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u104 Z1952 104),(R (R (R Z5649 u32 32) u117 117) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),Z6252,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4246 u22 22),(R (R Z7288 u52 52) u116 116),(R Z4246 u22 22),(R Z4246 u22 22)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4564,(R Z7756 u28 28),(R Z163 u12 12)⟩,⟨Z1189,(R (R Z5306 u22 22) u127 127),Z1189,Z1189⟩,⟨Z2237,(R (R Z5785 u117 117) u127 127),Z2237,Z2237⟩,⟨Z3422,Z6484,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R Z4960 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R (R Z5520 u29 29) u32 32) u93 93) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5962,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3668,Z6672,Z3668,Z3668⟩⟩,⟨⟨Z696,(R (R Z5051 u14 14) u117 117),Z696,Z696⟩,⟨Z1793,(R Z5592 u32 32),Z1793,Z1793⟩,⟨Z2826,Z6122,Z2826,Z2826⟩,⟨Z3868,(R (R Z6883 u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z940,(R Z5175 u84 84),Z940,Z940⟩,⟨(R u104 Z2068 104),Z5678,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u57 Z3034 57),(R Z6302 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4366 u127 127),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4402 u29 29) u93 93),(R (R Z7564 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5228 u22 22) u29 29) u93 93),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u57 Z2102 57),Z5714,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),(R Z6348 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z270 u22 22),Z4654,Z7819,(R Z270 u22 22)⟩,⟨(R u121 Z1276 121),(R Z5438 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2272 76),(R Z5812 u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3503,(R Z6538 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z484,(R (R (R Z4983 u14 14) u32 32) u109 109),Z484,Z484⟩,⟨(R u65 Z1700 65),(R (R Z5544 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6002,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z6744,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1851 104),(R Z5615 u32 32),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6184,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4098 u14 14),(R (R Z7051 u52 52) u116 116),(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4422 u32 32),Z7627,(R u1 Z41 1)⟩,⟨Z1121,(R Z5247 u22 22),Z1121,Z1121⟩,⟨Z2171,Z5750,Z2171,Z2171⟩,⟨Z3324,Z6402,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4911 u14 14) u84 84),(R (R Z7852 u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z1372,(R Z5472 u127 127),Z1372,Z1372⟩,⟨(R u76 Z2288 76),(R (R Z5837 u109 109) u127 127),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3563,Z6586,Z3563,Z3563⟩⟩,⟨⟨Z545,(R Z5010 u14 14),Z545,Z545⟩,⟨Z1740,(R (R (R Z5563 u29 29) u93 93) u109 109),Z1740,Z1740⟩,⟨Z2613,(R Z6042 u80 80),Z2613,Z2613⟩,⟨Z3789,Z6802,Z3789,Z3789⟩⟩,⟨⟨Z833,(R (R Z5118 u32 32) u84 84),Z833,Z833⟩,⟨Z1897,(R Z5633 u32 32),Z1897,Z1897⟩,⟨(R u121 Z2950 121),Z6224,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4172 u84 84),(R (R Z7236 u52 52) u116 116),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨Z88,Z4490,(R (R Z7716 u52 52) u116 116),Z88⟩,⟨(R u7 Z1149 7),(R Z5278 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨Z3375,(R (R Z6442 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4931 u14 14) u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1439 76),(R Z5508 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2407,(R Z5863 u117 117),Z2407,Z2407⟩,⟨Z3633,Z6638,Z3633,Z3633⟩⟩,⟨⟨Z599,(R (R Z5033 u14 14) u109 109),Z599,Z599⟩,⟨Z1762,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1762,Z1762⟩,⟨Z2732,Z6092,Z2732,Z2732⟩,⟨Z3835,(R Z6841 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z909,(R (R Z5153 u84 84) u117 117),Z909,Z909⟩,⟨(R u104 Z1962 104),Z5661,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6264,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4316 u29 29) u93 93),(R (R Z7292 u52 52) u116 116),(R (R Z4316 u29 29) u93 93),(R (R Z4316 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4578,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u76 Z178 76)⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R Z5419 u29 29) u93 93),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2241,(R Z5790 u109 109),Z2241,Z2241⟩,⟨Z3428,(R Z6496 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,(R (R (R Z5524 u29 29) u93 93) u109 109),Z1637,Z1637⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z5970 u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3677,Z6698,Z3677,Z3677⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5056 u14 14) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1813 u103 103),(R Z5596 u32 32),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2830,Z6134,Z2830,Z2830⟩,⟨Z3882,(R (R (R Z6944 u52 52) u80 80) u116 116),Z3882,Z3882⟩⟩,⟨⟨Z954,(R (R Z5186 u84 84) u127 127),Z954,Z954⟩,⟨(R u104 Z2073 104),Z5688,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u121 Z3058 121),(R (R Z6312 u28 28) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4373 u29 29) u93 93),(R (R (R Z7472 u52 52) u80 80) u116 116),(R (R Z4373 u29 29) u93 93),(R (R Z4373 u29 29) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35098 ok35098)
