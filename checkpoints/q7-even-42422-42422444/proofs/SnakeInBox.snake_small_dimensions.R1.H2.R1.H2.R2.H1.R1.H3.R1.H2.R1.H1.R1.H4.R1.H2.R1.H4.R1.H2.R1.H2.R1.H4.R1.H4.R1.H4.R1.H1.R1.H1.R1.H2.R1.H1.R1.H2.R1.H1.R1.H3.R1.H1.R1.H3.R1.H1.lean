import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37266 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 1044946171204288532) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8264916049926136627228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1035927976699183158) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742765) (lf 137999715434528) (lf 7315742765) (lf 7315742765))) (node (node (lf 109960827576454) (lf 15435874315) (lf 999889283538255904) (lf 109960827576454)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 105560230543424) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 1130517869235929162) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 116557561593940) (lf 7453340383171314171946) (lf 11879456905)) (node (lf 4094124061) (lf 116561923440716) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 1035944470044786772) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 7674737322161552801800) (lf 3260687) (lf 3260687))) (node (node (lf 120956816408716) (lf 1116992771199516696) (lf 120956816408716) (lf 120956816408716)) (node (lf 97926681115941660810297348) (lf 8412580083304722071596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497681061) (lf 1130512367248523272) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506497) (lf 7674701295563557027852) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597573) (lf 3416479) (lf 7453250300183650320406) (lf 1597573)) (node (lf 94569476931722) (lf 900805692213379100) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291233317385855918090) (lf 918839882200645690) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584145487) (lf 1130507971080994852) (lf 7584145487) (lf 7584145487))) (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 909831583300042784) (lf 81000834017453136398098442)) (node (lf 12282388643) (lf 11543593004) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 1026930672914841672) (lf 123709085556937) (lf 123709085556937)) (node (lf 761917) (lf 882780298318872584) (lf 761917) (lf 761917))) (node (node (lf 10182981044251920580612) (lf 123152416636939) (lf 7453367408067613327408) (lf 10182981044251920580612)) (node (lf 4228309023) (lf 136353669906516) (lf 4228309023) (lf 4228309023)) (node (lf 53332690034767) (lf 1117019159478976598) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440925) (lf 855760899175251980) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 109958679560216) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 1008900880974168108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 1130512367516958732) (lf 7986798631) (lf 7986798631)) (node (lf 3260747) (lf 909809593067159572) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 3892510731) (lf 7305793441184017317910) (lf 4630585349)) (node (lf 95119232770189) (lf 900805693153017884) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 1117009263874179130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312604388730732592) (lf 1130507971483648042) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 385055) (lf 100061598367755) (lf 7010510435711887654948) (lf 385055)) (node (lf 101717107957911) (lf 12885426234) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995625029) (lf 8265096220299510841420) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303889002688) (lf 101164196823048) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 13745439023113) (lf 954848888546885656) (lf 936859785516154954) (lf 13745439023113)) (node (lf 1441187618913386528) (lf 15033303136) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1843297) (lf 123152819372128) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 828747003226963980) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 123151745499160) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 100061598400566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 111058526748692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359067) (lf 12348293140) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 85769423388683) (lf 909811792090497050) (lf 319495)) (node (lf 4228243499) (lf 85767947468828) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898083468) (lf 7517061178) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056371) (lf 138002266783818) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 105558888153099) (lf 855785095410728998) (lf 1695919)) (node (lf 16711622839) (lf 123158187999296) (lf 16711622839) (lf 16711622839)) (node (lf 16644735176) (lf 9150611993433217990732) (lf 16644735176) (lf 16644735176)) (node (lf 3383707) (lf 8560081958509419560968) (lf 3383707) (lf 3383707))) (node (node (lf 86871888846986) (lf 15033171992) (lf 8560289153779092930622) (lf 86871888846986)) (node (lf 13356277955) (lf 819749697698054188) (lf 13356277955) (lf 13356277955)) (node (lf 6778806307) (lf 138000521404464) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 8560027917512914272268) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 10469457948) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 9150485880549023481910) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 1130525562327777302) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457381) (lf 104465953177620) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286727) (lf 3252619) (lf 6272586621870053474326) (lf 286727)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1008906379203444790) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 16845832224) (lf 7315693645) (lf 7315693645))) (node (node (lf 221195) (lf 917511) (lf 999892582073188384) (lf 221195)) (node (lf 106114751783085) (lf 1116978477548830748) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434573) (lf 1008911877164236864) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 1130525566220091472) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 7114244107) (lf 7453376411968333201450) (lf 1543675923)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 7114276950) (lf 6510321693) (lf 6510321693)) (node (lf 3227925) (lf 8560199052099731406856) (lf 3227925) (lf 3227925))) (node (node (lf 2214846491) (lf 7114014744) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 8412616112101741101100) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 1130531058946473992) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227973) (lf 7674755338759085572108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597575) (lf 3539325) (lf 8560081966206000955414) (lf 1597575)) (node (lf 33538393350187) (lf 85769020981276) (lf 33538393350187) (lf 33538393350187)) (node (lf 113263389532298) (lf 1026926274868150330) (lf 113263389532298) (lf 113263389532298)) (node (lf 7181492303) (lf 1130496976098770982) (lf 7181492303) (lf 7181492303))) (node (node (lf 112710479093893) (lf 94567328858156) (lf 891820483057057824) (lf 112710479093893)) (node (lf 1507506) (lf 105565330604086) (lf 1507506) (lf 1507506)) (node (lf 1008921229322158224) (lf 109958277054536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 1044909887320129544) (lf 2056413) (lf 2056413))) (node (node (lf 47832446984211) (lf 125351439925259) (lf 7674737344151785357360) (lf 47832446984211)) (node (lf 105565935550638) (lf 15435874390) (lf 105565935550638) (lf 105565935550638)) (node (lf 6510338079) (lf 1035951066443415642) (lf 6510338079) (lf 6510338079)) (node (lf 3211553) (lf 936825693675880460) (lf 3211553) (lf 3211553))) (node (node (lf 999903581552459926) (lf 112157300195352) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1026915280154820652) (lf 1630279) (lf 1630279)) (node (lf 135805324288199) (lf 1130525561656688652) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490125) (lf 738675003700232212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 10470121500) (lf 7674737329858134196246) (lf 2483200005)) (node (lf 130303739076749) (lf 900805694897848348) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 136347495612474) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 1130517867088445482) (lf 974947) (lf 974947))) (node (node (lf 1187975) (lf 105557411708939) (lf 7453277329477995986980) (lf 1187975)) (node (lf 101717107859607) (lf 704570) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 112157300277324) (lf 14832804037) (lf 14832804037)) (node (lf 3219847) (lf 909801896485847048) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 85769020735512) (lf 1044949475108126800) (lf 32437539397651)) (node (lf 1153027620231119024) (lf 15301738596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1585320401457348688) (lf 9150621013826612281444) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 1026943867054456856) (lf 3422871587) (lf 3422871587)) (node (lf 927851487757353094) (lf 1116992771199549494) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129454243913) (lf 1130488178931875862) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490139) (lf 111055640723476) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1368199) (lf 12214255627) (lf 7453232287984164061210) (lf 1368199)) (node (lf 516143) (lf 1026906483659063324) (lf 516143) (lf 516143)) (node (lf 6376005711) (lf 900825484362317888) (lf 6376005711) (lf 6376005711)) (node (lf 1126035161941164210) (lf 1130512370872401982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 2214731789) (lf 1026926274868150283) (lf 7674701309857208188966) (lf 2214731789)) (node (lf 34638710399003) (lf 12885819456) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189211) (lf 1117004865827848268) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 999900281473581064) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 917528) (lf 8560226106682844512324) (lf 18143888236565)) (node (lf 13624729795) (lf 954857684640153644) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 138003608412254) (lf 15369789635) (lf 15369789635)) (node (lf 3473723) (lf 7010528436916257636364) (lf 3473723) (lf 3473723))) (node (node (lf 11611185315) (lf 116558702215196) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077023300) (lf 918834386655871030) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 1130494776270176282) (lf 7315742795) (lf 7315742795)) (node (lf 3342697) (lf 891817184522125332) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 101165136347158) (lf 548875)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1026920778115612726) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 111058526748704) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 16643981323) (lf 104465953177632) (lf 1269899)) (node (lf 97318457409680) (lf 109962706092076) (lf 97318457409680) (lf 97318457409680)) (node (lf 62127843418185) (lf 1035933474928508992) (lf 62127843418185) (lf 62127843418185)) (node (lf 206716307161204) (lf 630578716770140168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 123154631229530) (lf 882806693846089776) (lf 12013723795)) (node (lf 35738356211759) (lf 136353133035596) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 1035951066443415638) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 675616911396077580) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 1026926274868150296) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 918828889500385324) (lf 117111478853765) (lf 117111478853765)) (node (lf 1062975421309026468) (lf 1130488178260787212) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3211591) (lf 8560289126291302236172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3441023) (lf 936849887629803542) (lf 1335443)) (node (lf 59926403964941) (lf 864776896402423836) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 1116998268757737530) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521123394619293742) (lf 1130511269750145062) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 1044942872669356064) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 12214517814) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1026930673317609544) (lf 6107603027) (lf 6107603027)) (node (lf 140754267504860) (lf 7231799291609604079624) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 84023517546408279848181766) (lf 9329049706) (lf 891817192172601406) (lf 84023517546408279848181766)) (node (lf 105015575691422) (lf 15033172058) (lf 105015575691422) (lf 105015575691422)) (node (lf 6376054863) (lf 1117018059967332442) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 7010438364923710062604) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 1026937269984591896) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 1035922479812231212) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 137999715434516) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342673) (lf 855768595756695572) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 864776894657298443) (lf 8560289131788860375062) (lf 11074084997)) (node (lf 1062944631225090188) (lf 918820093004709916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 123152416636986) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 1130511270421233712) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 7114014727) (lf 7231979450987862016036) (lf 1302667)) (node (lf 100617327796375) (lf 15435874362) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 112157300310092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 7453223270889304653832) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 12214255640) (lf 8191237178713918963774) (lf 50031738707987)) (node (lf 1597507) (lf 136354877866086) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 126451354255462) (lf 17248821471) (lf 17248821471)) (node (lf 3211569) (lf 765688905285763084) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 1117015860944044056) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 864791190053584950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500738633) (lf 1130496975025029142) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375457) (lf 909817289648668692) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9739988966106397196292) (lf 1138746) (lf 7453277323980437848090) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 1116978477548650524) (lf 11745452199) (lf 11745452199)) (node (lf 647243) (lf 900825486107148352) (lf 647243) (lf 647243)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 3288473609) (lf 112156226453515) (lf 828759099868315690) (lf 3288473609)) (node (lf 32439015923739) (lf 13422477384) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765570287955625001034) (lf 1008922871206723668) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 7453340364479616499720) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1008900880973791256) (lf 8560199086184591867974) (lf 15944730714125)) (node (lf 15235375299) (lf 1035922479140782124) (lf 15235375299) (lf 15235375299)) (node (lf 1035953273856082082) (lf 1130488177992351752) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 828759097855049740) (lf 3244351) (lf 3244351))) (node (node (lf 15369347237) (lf 126454307012636) (lf 15369347237) (lf 15369347237)) (node (lf 110514274869385) (lf 954863183674900534) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181459531) (lf 138001058578458) (lf 7181459531) (lf 7181459531)) (node (lf 3457387) (lf 1044939574134423572) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7010501420816051503126) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 819740901202378780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 9150620988537844842550) (lf 58829979639883) (lf 58829979639883)) (node (lf 925803) (lf 1130494776941264932) (lf 925803) (lf 925803))) (node (node (lf 42334217805837) (lf 94561892663307) (lf 114361557975072) (lf 42334217805837)) (node (lf 3959873587) (lf 11543461932) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 954873078205808712) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315186360) (lf 693629111150739464) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 945853788618670227) (lf 9329000538) (lf 7453340386469849055280) (lf 945853788618670227)) (node (lf 34638576148527) (lf 125358553464916) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832803997) (lf 125351439925334) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 747674506507747340) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 109957203165208) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 954857686519414828) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 1130496974353940492) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 101165136265236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 1105944) (lf 7453340372176197894166) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 864776897878818844) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 112157702848570) (lf 42336231399437) (lf 42336231399437)) (node (lf 7583965233) (lf 1130525563401519142) (lf 7583965233) (lf 7583965233))) (node (node (lf 385041) (lf 100059450884107) (lf 936859778536783904) (lf 385041)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586627) (lf 1035937872975020104) (lf 6107586627) (lf 6107586627)) (node (lf 210014640521278) (lf 8559964864919107715080) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100065692762246) (lf 774704900767711256) (lf 909834889216999492) (lf 100065692762246)) (node (lf 35738221944865) (lf 917594) (lf 35738221944865) (lf 35738221944865)) (node (lf 15034212510) (lf 1026943867457142880) (lf 15034212510) (lf 15034212510)) (node (lf 3227943) (lf 8559964867118130970636) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 6040502296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98530627489893313900199942) (lf 900819985864540214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 16845832212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490133) (lf 936833390257324052) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221798021) (lf 1026906483658555403) (lf 101165404782618) (lf 13221798021)) (node (lf 3288719399) (lf 954848888949997596) (lf 3288719399) (lf 3288719399)) (node (lf 8117504253868195217548) (lf 125351842578490) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 136347495383047) (lf 8191210142822503530532) (lf 1433735)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711852233) (lf 1008918474234003532) (lf 16711852233) (lf 16711852233)) (node (lf 3449251) (lf 7231916385199915925512) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 13690830872) (lf 8191246185913173721150) (lf 85232590957989897410068490)) (node (lf 5570617411) (lf 819749694074175532) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 16845283360) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 909804095509102604) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 126450951569432) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 9150449851752004452406) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 1130511268676403222) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 909820588183601172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 14227767307) (lf 8191210137324945391642) (lf 79174032212100)) (node (lf 1450033) (lf 1008892085954936860) (lf 1450033) (lf 1450033)) (node (lf 14027448523) (lf 954868681233039424) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 1130514570432561222) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 112157702848523) (lf 891813892698193962) (lf 5436219409)) (node (lf 11584825526706189451290) (lf 126457259802696) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287405265141786) (lf 1008922872280514644) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 100059450884120) (lf 8191291228506517274698) (lf 85837127663781805736280076)) (node (lf 55530505183301) (lf 7379562415175108132908) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280644) (lf 1130496974085505032) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3375425) (lf 855785093665898508) (lf 3375425) (lf 3375425))) (node (node (lf 56628540203047) (lf 774704901707366428) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 1035927976699150390) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 909811794976522266) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 909835981346619412) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 1044949469739221012) (lf 155653)) (node (lf 127005875298467) (lf 8412490002516081475612) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 100062672404534) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 137999849668640) (lf 7584194661) (lf 7584194661))) (node (node (lf 109960827576452) (lf 1106026) (lf 909818389160312864) (lf 109960827576452)) (node (lf 11216124826914795126800) (lf 1035913683316555804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 105560633196608) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 1130525565817438282) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 8191210146121038413866) (lf 14026940553)) (node (lf 4362575917) (lf 13690912844) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 116555749605460) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 120956816408716) (lf 105557411708952) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853827) (lf 8486367059599694495788) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 1130514566271811592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 8560145011103226118156) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138823) (lf 3441021) (lf 8191120063133374562326) (lf 1138823)) (node (lf 95668988559498) (lf 918820090991296540) (lf 95668988559498) (lf 95668988559498)) (node (lf 99740291233317385788735498) (lf 954868679756480570) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925775) (lf 1130512369127571492) (lf 925775) (lf 925775))) (node (node (lf 95118293082253) (lf 94563771711499) (lf 936853181466918944) (lf 95118293082253)) (node (lf 12282388627) (lf 11543642156) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 109958277021768) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711431637323710524) (lf 891787497707831304) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1237015) (lf 123154631311456) (lf 7674728336952530599984) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 737366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510338139) (lf 7517061206) (lf 6510338139) (lf 6510338139)) (node (lf 3490077) (lf 882782497342128140) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 954875276826345496) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 94565114265644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 909804098395127820) (lf 6912794663) (lf 6912794663)) (node (lf 3293515) (lf 999881586956746772) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 105557411430411) (lf 7453367393773962166294) (lf 1409392645)) (node (lf 97318390243469) (lf 900805693421453340) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 123151745466426) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 1130511270018580522) (lf 974965) (lf 974965))) (node (node (lf 647199) (lf 100064886997046) (lf 7453232293481722200100) (lf 647199)) (node (lf 105015777091751) (lf 13422362682) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 954875278302806092) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3162371) (lf 855758700152094728) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 85767946993688) (lf 999910180299456586) (lf 18143619768329)) (node (lf 106115691389105) (lf 136354475212896) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051105) (lf 1117015860944126048) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 7114276888) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1035927976698921014) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755045) (lf 138002265882644) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391835) (lf 104457765650452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 581639) (lf 85771236016156) (lf 936833390257373210) (lf 581639)) (node (lf 385067) (lf 1008892084881113116) (lf 385067) (lf 385067)) (node (lf 1695823) (lf 136347495825466) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 138002669437008) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 105559156588555) (lf 909828290939273254) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644833480) (lf 1035940071595622476) (lf 16644833480) (lf 16644833480)) (node (lf 3178761) (lf 882806691161735176) (lf 3178761) (lf 3178761))) (node (node (lf 85772310036618) (lf 15301640216) (lf 7674737355146901635140) (lf 85772310036618)) (node (lf 13624713411) (lf 9150404810258172526636) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 138001460928574) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506533) (lf 111063023042580) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 828747003898052630) (lf 548871)) (node (lf 1035927981061849222) (lf 819740897981153308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399305) (lf 1008906379606097974) (lf 14027399305) (lf 14027399305)) (node (lf 7315693613) (lf 138001460477984) (lf 7315693613) (lf 7315693613))) (node (node (lf 352267) (lf 1106032) (lf 855780690384781344) (lf 352267)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 9150593972437638709312) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 1130531064717836382) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 9329000534) (lf 8560181056392919564330) (lf 1812111379)) (node (lf 35738356244535) (lf 126457528238156) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 7516930134) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 8191291192222633558024) (lf 3277077) (lf 3277077))) (node (node (lf 2214846487) (lf 7516667928) (lf 2214846487) (lf 2214846487)) (node (lf 117111747322053) (lf 900814490588217388) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062977070778040516) (lf 76973665845260) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3260741) (lf 8191264172823892541452) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204363) (lf 3359103) (lf 855785094336987158) (lf 1204363)) (node (lf 26941055131661) (lf 85769423634460) (lf 26941055131661) (lf 26941055131661)) (node (lf 112163810721930) (lf 1035933474257109050) (lf 112163810721930) (lf 112163810721930)) (node (lf 876623) (lf 1130500274633703462) (lf 876623) (lf 876623))) (node (node (lf 112711552966797) (lf 1008900880973791243) (lf 909834881834975264) (lf 112711552966797)) (node (lf 1458340) (lf 109963377180726) (lf 1458340) (lf 1458340)) (node (lf 1008921229187940496) (lf 1008916274808094792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105581) (lf 6493929528659879837704) (lf 2105581) (lf 2105581))) (node (node (lf 47832447049751) (lf 125351842578439) (lf 7674755358550294872112) (lf 47832447049751)) (node (lf 105565935550622) (lf 868438) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376087639) (lf 123152416637018) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 999876089398591500) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749209) (lf 112157702848536) (lf 35736342749209) (lf 35736342749209)) (node (lf 56629748359235) (lf 1026915280557473836) (lf 56629748359235) (lf 56629748359235)) (node (lf 135805324288167) (lf 137998775795732) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178833) (lf 747682203089190932) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 8560181045397803286550) (lf 4630683653)) (node (lf 792728653582860428) (lf 7822338307344378200092) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301381) (lf 126450683035706) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 105562444922938) (lf 8560081973902582349860) (lf 1302673)) (node (lf 135802102669479) (lf 737338) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960574963908) (lf 112157702930508) (lf 120960574963908) (lf 120960574963908)) (node (lf 3227907) (lf 936823494652723208) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 85769423388696) (lf 7305793463174249873470) (lf 50029725442067)) (node (lf 140750441922744) (lf 136354743648356) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457348640) (lf 125351842627684) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391789) (lf 7674539165976971395084) (lf 3391789) (lf 3391789))) (node (node (lf 6644097059) (lf 1035951066443415576) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 7379562420672666271798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 137998775877654) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539291) (lf 114354578259988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1630343) (lf 12214951990) (lf 828755800259641370) (lf 1630343)) (node (lf 11879702699) (lf 1035913683048022044) (lf 11879702699) (lf 11879702699)) (node (lf 663631) (lf 900825484630753344) (lf 663631) (lf 663631)) (node (lf 991349) (lf 909831586185822270) (lf 991349) (lf 991349))) (node (node (lf 3288473613) (lf 105560230330379) (lf 8191210143922015158310) (lf 3288473613)) (node (lf 33539064422427) (lf 136352327729216) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398212635) (lf 116555346788436) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 1044936277747367944) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 16643981336) (lf 8560289157077627813956) (lf 18143888236557)) (node (lf 14161600707) (lf 94563771826220) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1130480481410842632) (lf 15369789603) (lf 15369789603)) (node (lf 3506491) (lf 7453250294686092181516) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 10469720092) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 918834387058524214) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742763) (lf 765696606900404250) (lf 7315742763) (lf 7315742763)) (node (lf 3359083) (lf 909831583300042772) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 855766396733489174) (lf 286739)) (node (lf 58827831877675) (lf 819740900128636956) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 9150611981338590085174) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 138002265882656) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 16644137080) (lf 107764488110112) (lf 1400971)) (node (lf 105564995960976) (lf 112161729380396) (lf 105564995960976) (lf 105564995960976)) (node (lf 62128917192781) (lf 105560633327680) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130745) (lf 7231754255613330292744) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161207443) (lf 125351037190155) (lf 909828291610361904) (lf 14161207443)) (node (lf 35738356211743) (lf 14227783764) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305037) (lf 123152416637014) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 693631310173995020) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 1035933474257109016) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 9150503889449974857772) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070777794724) (lf 137998104789004) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3227975) (lf 693636807732150292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3506559) (lf 1044936278686892054) (lf 1597587)) (node (lf 26941055082509) (lf 8412580074508629049372) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140427) (lf 109958679560250) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194609) (lf 1130512369261789222) (lf 7584194609) (lf 7584194609))) (node (node (lf 7527046286980976582794) (lf 94565516541963) (lf 909835981346619424) (lf 7527046286980976582794)) (node (lf 34638307680279) (lf 12214550582) (lf 34638307680279) (lf 34638307680279)) (node (lf 5704933443) (lf 1026930673720262728) (lf 5704933443) (lf 5704933443)) (node (lf 974943) (lf 7305586267904576503816) (lf 974943) (lf 974943))) (node (node (lf 84023517546408279781031942) (lf 136348770959466) (lf 936853188446388286) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 15301640282) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 126450951569498) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 7231799293808627335180) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 116555346771992) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834057990211) (lf 94565517049900) (lf 47834057990211) (lf 47834057990211)) (node (lf 1108013067185963206) (lf 137999849668628) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3375445) (lf 882790193923571732) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221568645) (lf 864776899690758172) (lf 738675003700281370) (lf 13221568645)) (node (lf 1062946280693858444) (lf 918820093407363100) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323533) (lf 123152819290170) (lf 130306155323533) (lf 130306155323533)) (node (lf 13651122103079349665842) (lf 1130512369932877872) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433739) (lf 7114014731) (lf 7305766427282834440228) (lf 1433739)) (node (lf 105015642742935) (lf 868410) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 112157702963276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 7453232278088559411208) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 475160) (lf 8560172060188781084734) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 917610) (lf 4765294659) (lf 4765294659)) (node (lf 15101305041) (lf 1117019159479058534) (lf 15101305041) (lf 15101305041)) (node (lf 3244337) (lf 855760899175350284) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 125351439925272) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1130500273559961622) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408225) (lf 855775192826560532) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 12885426187) (lf 909828290133966874) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 8412724189696705167388) (lf 12819226795) (lf 12819226795)) (node (lf 6375989319) (lf 918839884214009920) (lf 6375989319) (lf 6375989319)) (node (lf 991351) (lf 1130531062570352702) (lf 991351) (lf 991351))) (node (node (lf 5435957257) (lf 1008918476045942860) (lf 7453277332776530870314) (lf 5435957257)) (node (lf 11584834534455804051498) (lf 13422510152) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12765570287955625000986) (lf 116555346821204) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 7674701293364533772296) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 1026915279751708696) (lf 8191291226307494019142) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 94565114003500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 137997836353544) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 7010555458514021908492) (lf 3277119) (lf 3277119))) (node (node (lf 15369281669) (lf 10469851164) (lf 15369281669) (lf 15369281669)) (node (lf 14027399367) (lf 954863184077553718) (lf 14027399367) (lf 14027399367)) (node (lf 7181459499) (lf 1130507970409906202) (lf 7181459499) (lf 7181459499)) (node (lf 3506539) (lf 909834881834975252) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7010510428015306260502) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 819740901605031964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 100063075188790) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584178255) (lf 1130496975964553252) (lf 7584178255) (lf 7584178255))) (node (node (lf 80999653353768227677749252) (lf 864785690750451723) (lf 122058139484192) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 123156845821996) (lf 1499315) (lf 1499315)) (node (lf 101553901283135817486237712) (lf 8412670170690432434248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958525) (lf 74768938336264) (lf 958525) (lf 958525))) (node (node (lf 46731190542357) (lf 7516930059) (lf 7674701315354766327856) (lf 46731190542357)) (node (lf 4228341815) (lf 126458065109076) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 125351842578518) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 765688905285664780) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1008916274136809496) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 94564040491052) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 1130500272888872972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490121) (lf 855766396733407252) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 196619) (lf 7674701301061115166742) (lf 872488965)) (node (lf 97318390292645) (lf 9150449837458353291292) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 116554004594746) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 1130531060959739942) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 647185) (lf 864791188308672523) (lf 999910174259494944) (lf 647185)) (node (lf 11437512784544503578646) (lf 12214681654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916739) (lf 9150620998433449492552) (lf 14295916739) (lf 14295916739)) (node (lf 17249018081) (lf 693629111553441800) (lf 17249018081) (lf 17249018081))) (node (node (lf 100066162565254) (lf 864776894657298456) (lf 936856486981271620) (lf 100066162565254)) (node (lf 1441187619047702576) (lf 125359358771296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123160269275294) (lf 1026943867859796064) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 6051225687487578062860) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 123151745466392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217785703672605851654) (lf 918834384642457654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108013067185733798) (lf 138001460477972) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359063) (lf 90162369658900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 882795696314450053) (lf 85769020735495) (lf 855768595756744730) (lf 882795696314450053)) (node (lf 4228259887) (lf 954848890023739420) (lf 4228259887) (lf 4228259887)) (node (lf 8707800064226900869260) (lf 1117018059967332410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 138001461477438) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 136348770959418) (lf 7453250308979743342630) (lf 1695879)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950537) (lf 9150593979034708475980) (lf 16711950537) (lf 16711950537)) (node (lf 3482023) (lf 7305703361494888349704) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 14227767320) (lf 8560181067388035842110) (lf 87421711769747)) (node (lf 6644359235) (lf 7084369473998944649260) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 137999716098084) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 936825693675978764) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 7517061144) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874311) (lf 8412616117599299239990) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608659657) (lf 1130512368188047382) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539297) (lf 855780690384781332) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900799099506311300) (lf 15033171975) (lf 8560172040397571784730) (lf 900799099506311300)) (node (lf 62126769446957) (lf 9150593952646429409308) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 105559156768832) (lf 14027448519) (lf 14027448519)) (node (lf 974935) (lf 1130517868967493702) (lf 974935) (lf 974935))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 909828291207708714) (lf 9731940489)) (node (lf 11584834533905444192282) (lf 13422641224) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 1026937270790029396) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 7453367386077380771848) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663780156267462668) (lf 864791188308672536) (lf 8560289163674697580624) (lf 85837127663780156267462668)) (node (lf 55531042054213) (lf 7822284272944942678060) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 1130500272620437512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408193) (lf 909828289194442764) (lf 3408193) (lf 3408193))) (node (node (lf 10846928735012479320070) (lf 7084324429206577840156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512009) (lf 100063075024950) (lf 13490512009) (lf 13490512009)) (node (lf 7584194667) (lf 1130514567479771162) (lf 7584194667) (lf 7584194667)) (node (lf 3309935) (lf 1044943972181000212) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 1044957166320730132) (lf 286725)) (node (lf 127005875364007) (lf 774704904928591900) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 1116992771199811638) (lf 13490495625) (lf 13490495625)) (node (lf 7584194637) (lf 138000118136864) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 868363) (lf 999890383049900064) (lf 1138699)) (node (lf 91882494649641645491191824) (lf 1035913683719208988) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999913480378728646) (lf 8412724209487914467392) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16712130791) (lf 1044946172076949578) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 123151745466379) (lf 7453367404769078444074) (lf 14027202705)) (node (lf 4362575901) (lf 13690945612) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 125351037190230) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 8560181037701221892104) (lf 3326223) (lf 3326223))) (node (node (lf 14765236364) (lf 109955995090968) (lf 14765236364) (lf 14765236364)) (node (lf 125907571876035) (lf 864785693569187884) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 1130517864806744072) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3473789) (lf 7010555464011580047382) (lf 1204359)) (node (lf 1417261) (lf 85767947239452) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 105558888153146) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 925743) (lf 1130514568150859812) (lf 925743) (lf 925743))) (node (node (lf 112710479126669) (lf 94567328825388) (lf 999903577189629984) (lf 112710479126669)) (node (lf 12416606373) (lf 136350985551916) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322191048) (lf 109958679674952) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105595) (lf 909801896485748744) (lf 2105595) (lf 2105595))) (node (node (lf 30238650343447) (lf 123152819290123) (lf 8560172052492199690288) (lf 30238650343447)) (node (lf 106115691372719) (lf 15033172054) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338135) (lf 136347495776342) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 891789696731086860) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 1008918473160097816) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 8412724198492798189612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608643271) (lf 1130514566540247052) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375437) (lf 1044917583901540372) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483134469) (lf 123151744958475) (lf 7674728322658879438870) (lf 2483134469)) (node (lf 130304007577765) (lf 8412616103305648078876) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 125351037157434) (lf 130306155323595) (lf 130306155323595)) (node (lf 958563) (lf 1130512369530224682) (lf 958563) (lf 958563))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 7453250307880231714852) (lf 81605370723245044590002182)) (node (lf 105015777091735) (lf 13690830906) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262509879316) (lf 954875278705459276) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3187075) (lf 882780298318970888) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 1026906483658555416) (lf 1044946176573243466) (lf 18143619751945)) (node (lf 141300197695665) (lf 126459138850916) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332689952801) (lf 1117015860944175200) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 7231817308207136849932) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 7516930072) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 100062672142390) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498697) (lf 138002668584980) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440987) (lf 107756703186964) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122439) (lf 1116978478823964700) (lf 7453223280784909303834) (lf 1122439)) (node (lf 4228243495) (lf 1116978477548617756) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 7527172407557188288576) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 138003608961118) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 105562445135936) (lf 7231979452087373643814) (lf 1187857)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 136354475966664) (lf 1035940071998275660) (lf 136354475966664) (lf 136354475966664)) (node (lf 3211529) (lf 909828288926007304) (lf 3211529) (lf 3211529))) (node (node (lf 86871821664394) (lf 15435874328) (lf 8560181070686570725444) (lf 86871821664394)) (node (lf 14161584323) (lf 864785690750566444) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 138002266234954) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 7453232280287582666764) (lf 3391803) (lf 3391803))) (node (node (lf 1315075282931302404) (lf 109961632350236) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093896) (lf 137999044313114) (lf 136355080093896) (lf 136355080093896)) (node (lf 3228009) (lf 127555697704980) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 7453178242589612261398) (lf 155659)) (node (lf 1035927981531652230) (lf 7084369465202851627036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 9150593966940080570422) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 138001863180320) (lf 7315497005) (lf 7315497005))) (node (node (lf 614411) (lf 917515) (lf 909823886718533664) (lf 614411)) (node (lf 864788446912544912) (lf 11543199788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192783) (lf 1026926275271098432) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583272) (lf 630578715964833800) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812127763) (lf 7516897291) (lf 7674755355251759988778) (lf 1812127763)) (node (lf 35738356244527) (lf 13691076684) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820701) (lf 136347495645270) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 8560226073697495678984) (lf 3162391) (lf 3162391))) (node (node (lf 4228128799) (lf 136347495383064) (lf 4228128799) (lf 4228128799)) (node (lf 125907840344261) (lf 8412634126500250615852) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070778040484) (lf 137998104690700) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3342661) (lf 8560199054298754662412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 3383707) (lf 882806692101259286) (lf 1335435)) (node (lf 59926672416811) (lf 1116978477548388380) (lf 59926672416811) (lf 59926672416811)) (node (lf 113263322349706) (lf 105560230330426) (lf 113263322349706) (lf 113263322349706)) (node (lf 876591) (lf 138001058676774) (lf 876591) (lf 876591))) (node (node (lf 6346382602072256233604) (lf 1008900883859898412) (lf 936856480001851424) (lf 6346382602072256233604)) (node (lf 1507492) (lf 112162400469046) (lf 1507492) (lf 1507492)) (node (lf 1728595) (lf 1008916275210747976) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 828744803935240200) (lf 2105565) (lf 2105565))) (node (node (lf 84022336846697872777953286) (lf 125351842578443) (lf 8560289146082511536176) (lf 84022336846697872777953286)) (node (lf 105565935485086) (lf 917590) (lf 105565935485086) (lf 105565935485086)) (node (lf 6376087631) (lf 123152819290202) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 1044912086343385100) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293663) (lf 1117004865827602456) (lf 53330676293663) (lf 53330676293663)) (node (lf 47834058006599) (lf 9150611975841031946284) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 137999044263956) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211601) (lf 765696601867108372) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 819740897712504843) (lf 7674755344256643710998) (lf 4630814725)) (node (lf 1062946280693907620) (lf 918820091662532636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 7114276922) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 138001058758704) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 6040272907) (lf 855785095276511268) (lf 1433745)) (node (lf 135802102669463) (lf 15033172026) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 1117004865827684428) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 999873890375434248) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 1116978477548142616) (lf 7453367415764194721854) (lf 50031738724379)) (node (lf 140750441922736) (lf 15435907174) (lf 140750441922736) (lf 140750441922736)) (node (lf 1585320401323032608) (lf 1117018059967381604) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 8191048000041778364428) (lf 3457325) (lf 3457325))) (node (node (lf 3422904355) (lf 123152416636952) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 7822284278442500816950) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642341) (lf 1130493676490096662) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277151) (lf 127550328406036) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 475143) (lf 7453250302382673575962) (lf 1122313)) (node (lf 11879702695) (lf 85769021243420) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 8412616123096857378880) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 1130514569895690302) (lf 958565) (lf 958565))) (node (node (lf 5435957261) (lf 105562445267008) (lf 8560145025396877279270) (lf 5435957261)) (node (lf 34638576115739) (lf 112163608428616) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 116555749441620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7231979435594699227144) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 864785690750451736) (lf 7674755370644922777670) (lf 33537319477275)) (node (lf 15235342531) (lf 94564040261676) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 137997836255240) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 8191120057635816423436) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 123155772080156) (lf 15369281699) (lf 15369281699)) (node (lf 13490512069) (lf 9150503894947532996662) (lf 13490512069) (lf 13490512069)) (node (lf 59930565173323) (lf 1130496975293464602) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391851) (lf 936853181466918932) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 909809593067241494) (lf 548883)) (node (lf 90067113590792198824411146) (lf 8412535038512355262492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1035927976967716918) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307430383788) (lf 138002668584992) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1663115) (lf 819749693805658123) (lf 108863999754272) (lf 1663115)) (node (lf 105564995944592) (lf 116559775957036) (lf 105564995944592) (lf 105564995944592)) (node (lf 62128917192777) (lf 8412634141893413404744) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018041) (lf 7453115184498247565320) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013756563) (lf 126453166162010) (lf 7231979457584931782704) (lf 12013756563)) (node (lf 4362592311) (lf 14227816532) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 123152819290198) (lf 15101304989) (lf 15101304989)) (node (lf 3162395) (lf 76967961591820) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1116998268757737496) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 954857684774584364) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 82465519747092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3539327) (lf 7231979443291280621590) (lf 1597603)) (node (lf 59926672416805) (lf 8486367050803601473564) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 1035940071326974010) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584161873) (lf 1130514568285077542) (lf 7584161873) (lf 7584161873))) (node (node (lf 7527046286980775231620) (lf 94567329038380) (lf 936857579513495584) (lf 7527046286980775231620)) (node (lf 34638307581975) (lf 123157516910646) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107619411) (lf 9150611991234194735176) (lf 6107619411) (lf 6107619411)) (node (lf 974911) (lf 7453160220494521352200) (lf 974911) (lf 974911))) (node (node (lf 819742003734659206) (lf 136348770959472) (lf 999903583229689918) (lf 819742003734659206)) (node (lf 35738356260913) (lf 15435874394) (lf 35738356260913) (lf 35738356260913)) (node (lf 15034212558) (lf 126451354222682) (lf 15034212558) (lf 15034212558)) (node (lf 3162407) (lf 7453160222693544607756) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 116555749425176) (lf 35736342700049) (lf 35736342700049)) (node (lf 56630151012419) (lf 1116987273641852972) (lf 56630151012419) (lf 56630151012419)) (node (lf 1108013067185963174) (lf 138000118136852) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391829) (lf 891797393312530452) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 85767946993675) (lf 747682203089240090) (lf 11074117765)) (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1117015860944044090) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 1130514568956166192) (lf 2056439) (lf 2056439))) (node (node (lf 1695883) (lf 9329000506) (lf 7453340379872779288612) (lf 1695883)) (node (lf 135801968320663) (lf 917562) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 1117004865827717196) (lf 15101239497) (lf 15101239497)) (node (lf 3350935) (lf 7453250292487068925960) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 12885426200) (lf 7453376422963449479230) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 16643981418) (lf 5033730115) (lf 5033730115)) (node (lf 17248821457) (lf 137998105485324) (lf 17248821457) (lf 17248821457)) (node (lf 3260721) (lf 882782497342226444) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 125351842578456) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8486367065097252634678) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 138001058545686) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440993) (lf 909818389160312852) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 12886040640) (lf 999900282681540634) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 8486511165991677591580) (lf 12819226791) (lf 12819226791)) (node (lf 647239) (lf 954868679890862144) (lf 647239) (lf 647239)) (node (lf 8121147495) (lf 1130512371275055172) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 112157300195339) (lf 8560081977201117233194) (lf 3288604689)) (node (lf 11584834534455804051482) (lf 123158724870216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12765570287955624935450) (lf 116555749474388) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 8191210127429340741640) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 94565113888792) (lf 8560226107782356140102) (lf 18143888187405)) (node (lf 1613893) (lf 94565516656684) (lf 1613893) (lf 1613893)) (node (lf 59930430971973) (lf 1130493675550572552) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309887) (lf 7453277316283856453644) (lf 3309887) (lf 3309887))) (node (node (lf 1026915284114751620) (lf 10469900316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 9150539923744552026166) (lf 128107132035271) (lf 128107132035271)) (node (lf 7181262891) (lf 1130511268944838682) (lf 7181262891) (lf 7181262891)) (node (lf 3539307) (lf 936856480001851412) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 7453232285785140805654) (lf 1204357)) (node (lf 783720904639398026) (lf 9150404801462079504412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 1116992771199991862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584178223) (lf 1130500274499485732) (lf 7584178223) (lf 7584178223))) (node (node (lf 81000833945388945089052676) (lf 864785695783780396) (lf 127555697704992) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 125355869110316) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461298487312) (lf 109957203279944) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 893021) (lf 792708304429285384) (lf 893021) (lf 893021))) (node (node (lf 10182728842672787832836) (lf 9329049690) (lf 8560145030894435418160) (lf 10182728842672787832836)) (node (lf 4228341791) (lf 14227947604) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1117018059967332438) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 792710503452540940) (lf 3293467) (lf 3293467))) (node (node (lf 10671579287) (lf 1026930672914726936) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1008900880974135340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913024039) (lf 138001058463756) (lf 6913024039) (lf 6913024039)) (node (lf 3195211) (lf 882787994900283412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 94560952975371) (lf 8191210135125922136086) (lf 1409359877)) (node (lf 97318390292621) (lf 7527172387765978988572) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 116555346772026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722695729) (lf 1130500274902138922) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 253963) (lf 900819990360948790) (lf 1044949469739221024) (lf 253963)) (node (lf 105015777091763) (lf 12214730806) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916691) (lf 1117002666804641864) (lf 14295916691) (lf 14295916691)) (node (lf 17249018049) (lf 7453178234893030866952) (lf 17249018049) (lf 17249018049))) (node (node (lf 819742003734659206) (lf 900805692213133336) (lf 1044942878038360132) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 126458870415456) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123160269275294) (lf 9150612004428334268512) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 7114244120) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821732469624815622) (lf 954863182198292534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108012517094375590) (lf 138001863180308) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424599) (lf 93461307195412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 73735) (lf 85769020735499) (lf 882790193923620890) (lf 73735)) (node (lf 401455) (lf 954848890426392604) (lf 401455) (lf 401455)) (node (lf 8707854109071898132620) (lf 126450951569466) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 138001998348358) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 918839886428602432) (lf 7010555472807673069606) (lf 1433759)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034122440) (lf 1026932872340865100) (lf 15034122440) (lf 15034122440)) (node (lf 3514795) (lf 7453277314084833198088) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 704536) (lf 7674755366246876266558) (lf 711654513434574986)) (node (lf 5570650179) (lf 7379517379178834346028) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 137999850315814) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 1044912086343483404) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 900819988146356278) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1130514567211335702) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 909823886718533652) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 15033171979) (lf 7674755346455666966554) (lf 900799099506311300)) (node (lf 62125695672337) (lf 1026906484061798428) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966989007) (lf 1008911876090445888) (lf 14966989007) (lf 14966989007)) (node (lf 974903) (lf 1130525565549002822) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 116557561544788) (lf 999900283755282474) (lf 11879456909)) (node (lf 4362575931) (lf 13422690376) (lf 4362575931) (lf 4362575931)) (node (lf 6510321755) (lf 9150611997831264501844) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 7674728314962298044424) (lf 3211535) (lf 3211535))) (node (node (lf 10537353356) (lf 900819985864507416) (lf 10537353356) (lf 10537353356)) (node (lf 55531042086981) (lf 864785692227010604) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 138001058430984) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440961) (lf 999900281742016524) (lf 3440961) (lf 3440961))) (node (node (lf 10847144907794593103878) (lf 7822194192156302082076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 1116992771199778870) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742821) (lf 1130517866014703642) (lf 7315742821) (lf 7315742821)) (node (lf 3342703) (lf 936859778536783892) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 693636808134836246) (lf 548869)) (node (lf 819750800901554310) (lf 774704905331245084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595131529) (lf 8412724203990356328502) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194605) (lf 138000520839200) (lf 7584194605) (lf 7584194605))) (node (node (lf 106507) (lf 1138794) (lf 909820588183601184) (lf 106507)) (node (lf 11216124835161333678096) (lf 85769424027676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712209) (lf 8486511185782886891584) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 1130531063375659082) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 126450683002891) (lf 8560172049193664806954) (lf 1204243)) (node (lf 4094009373) (lf 123158993305676) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 126450683035734) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 7674755336560062316552) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 125351036928024) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 864785693971841068) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474179749) (lf 1130525561388253192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 7453376395475658784780) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3506557) (lf 7453277321781414592534) (lf 1335431)) (node (lf 26941055131685) (lf 1026906483658801180) (lf 26941055131685) (lf 26941055131685)) (node (lf 927853687049044106) (lf 105559156588602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 876647) (lf 1130525563267301412) (lf 876647) (lf 876647))) (node (node (lf 95118293049477) (lf 94564040146951) (lf 1044939574134423584) (lf 95118293049477)) (node (lf 12349489316) (lf 12214288438) (lf 12349489316) (lf 12349489316)) (node (lf 941365585509941392) (lf 1008916274136957000) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056429) (lf 936823494652624904) (lf 2056429) (lf 2056429))) (node (node (lf 47832447000599) (lf 1117015862219309152) (lf 7453376415266868084784) (lf 47832447000599)) (node (lf 864796144030826654) (lf 15301640278) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 1026943867054456922) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178785) (lf 909804095509004300) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1026932871938015256) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 1008900882047959084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608643239) (lf 1130517865075179532) (lf 128108608643239) (lf 128108608643239)) (node (lf 3457357) (lf 84664543035412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 9329000472) (lf 8560172038198548529174) (lf 4630618117)) (node (lf 130304007577741) (lf 900805694495195164) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7114244154) (lf 114912724082829) (lf 114912724082829)) (node (lf 958547) (lf 1130514568553513002) (lf 958547) (lf 958547))) (node (node (lf 1187979) (lf 100063074762763) (lf 8560054952304818077732) (lf 1187979)) (node (lf 135802505339063) (lf 14227767354) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916741) (lf 9150539935839179931724) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 891787497707929608) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1035913683047514136) (lf 999913478834339920) (lf 1269787)) (node (lf 106115624272048) (lf 15301689444) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332555735073) (lf 1035953266137808996) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 136347495645208) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 100063074795574) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 138003608223764) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473755) (lf 108856349032468) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 828753601236353050) (lf 1237127)) (node (lf 385063) (lf 1008892084881145884) (lf 385063) (lf 385063)) (node (lf 5436465223) (lf 7822320312737077985344) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 1008911876090232843) (lf 7453340380972290916390) (lf 1140957193)) (node (lf 136352328261814) (lf 12885770304) (lf 136352328261814) (lf 136352328261814)) (node (lf 52233044189259) (lf 112157703094348) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 936849886690279432) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 868376) (lf 8560199085085080240196) (lf 1286173)) (node (lf 15235326147) (lf 900814488306401324) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 138002668888144) (lf 15504023779) (lf 15504023779)) (node (lf 3440955) (lf 828755799320117260) (lf 3440955) (lf 3440955))) (node (node (lf 10773348923200854310916) (lf 112160655638556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 8486421108292781178934) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080077512) (lf 1130493676758532122) (lf 136355080077512) (lf 136355080077512)) (node (lf 3309929) (lf 882809985133166612) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 792716001010778134) (lf 286731)) (node (lf 8486322024707295297670) (lf 7379517370382741323804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 1026920777712959542) (lf 15638012041) (lf 15638012041)) (node (lf 15906676941) (lf 138001997414432) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155211) (lf 1138800) (lf 1044931877552914464) (lf 1155211)) (node (lf 105564995961004) (lf 105564659515436) (lf 105564995961004) (lf 105564995961004)) (node (lf 53331750395977) (lf 1035933474525855808) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988264583272) (lf 5682227753418909384712) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 123151745499147) (lf 855785096081817648) (lf 10403111059)) (node (lf 4362592315) (lf 13691125836) (lf 4362592315) (lf 4362592315)) (node (lf 6241755165) (lf 1026943867054456918) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 8560289124092278980616) (lf 3227927) (lf 3227927))) (node (node (lf 6375612447) (lf 900825483422728216) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 918828889097732140) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044961022799544484) (lf 1130485979237498892) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 8560226075896518934540) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 3408255) (lf 891813891356016662) (lf 1597579)) (node (lf 24741897609229) (lf 7379562406379015110684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 105560632983610) (lf 1679437) (lf 1679437)) (node (lf 843855) (lf 1130507971215212582) (lf 843855) (lf 843855))) (node (node (lf 7526974222789667537028) (lf 94565113888779) (lf 999906875724562464) (lf 7526974222789667537028)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 8486529204579442917448) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 7010438362724686807048) (lf 1941725) (lf 1941725))) (node (node (lf 84023517438318590189256710) (lf 7517061131) (lf 882809992917844030) (lf 84023517438318590189256710)) (node (lf 864796144030826654) (lf 16643981398) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087583) (lf 1117015860944044122) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 5682272791614206427148) (lf 3178789) (lf 3178789))) (node (node (lf 35736342732825) (lf 116554273030168) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 1035922479409578028) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 16844587028) (lf 127008828350631) (lf 127008828350631)) (node (lf 3244369) (lf 101165404733460) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 819740903416971292) (lf 8560226081394077073430) (lf 9463472261)) (node (lf 1062946280693907596) (lf 918820091930968092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 7516930106) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 1130507971886301232) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 126452897726522) (lf 909828290805055524) (lf 1695889)) (node (lf 105015642841255) (lf 15301640250) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856248672326) (lf 1008918473160212556) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3285391) (lf 1044909887320227848) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 11543085080) (lf 7674728344649111994430) (lf 50031738740763)) (node (lf 140750441873584) (lf 15435956326) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101321425) (lf 1117018059967430756) (lf 15101321425) (lf 15101321425)) (node (lf 3178801) (lf 738667307118886924) (lf 3178801) (lf 3178801))) (node (node (lf 6644129827) (lf 123152819290136) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 864791189785149494) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129454227529) (lf 1130494776001740822) (lf 62129454227529) (lf 62129454227529)) (node (lf 3318163) (lf 855774093314916372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271621) (lf 475147) (lf 828759098794573850) (lf 13745036271621)) (node (lf 12819243183) (lf 85769423896604) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 900825485704495168) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 1130517868430622782) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 105560632983563) (lf 8560172046994641551398) (lf 2214731785)) (node (lf 34638576050203) (lf 116561655005256) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1117009263874195540) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7305766411889671651336) (lf 3178765) (lf 3178765))) (node (node (lf 51129505521691) (lf 954857684640038936) (lf 8191264204709729747014) (lf 51129505521691)) (node (lf 14161633475) (lf 1026915279751823404) (lf 14161633475) (lf 14161633475)) (node (lf 15504007331) (lf 1130485978969063432) (lf 15504007331) (lf 15504007331)) (node (lf 3211583) (lf 8560054939110678544396) (lf 3211583) (lf 3211583))) (node (node (lf 11611185285) (lf 125354795368476) (lf 11611185285) (lf 11611185285)) (node (lf 128106595147973) (lf 8265096208204882935862) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930565173291) (lf 1130500273828397082) (lf 59930565173291) (lf 59930565173291)) (node (lf 3441003) (lf 999903577189629972) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 1044917583901622294) (lf 548899)) (node (lf 90068884478223274941366282) (lf 8486322014807327686684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1035927977370370102) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584178279) (lf 138003608223776) (lf 7584178279) (lf 7584178279))) (node (node (lf 1155085) (lf 819749699509993516) (lf 111063023042592) (lf 1155085)) (node (lf 1466419) (lf 11543429164) (lf 1466419) (lf 1466419)) (node (lf 62128917192721) (lf 918844282260521032) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712016057) (lf 7674476113383164837896) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161240211) (lf 7114276875) (lf 7305766433879904206896) (lf 14161240211)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1117015860944044118) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 738667307118788620) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 918844280247222296) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 954857685043019820) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 1130494775330652172) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 792716001010696212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 85771235328024) (lf 7305766419586253045782) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 864776897476165660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 112157300195386) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161841) (lf 1130517866820010022) (lf 7584161841) (lf 7584161841))) (node (node (lf 253969) (lf 1116987274916986924) (lf 1044943972181000224) (lf 253969)) (node (lf 65425170161687) (lf 125356540198966) (lf 65425170161687) (lf 65425170161687)) (node (lf 5839151123) (lf 1035937872572366920) (lf 5839151123) (lf 5839151123)) (node (lf 778303) (lf 7674521149379438624776) (lf 778303) (lf 778303))) (node (node (lf 86871553228934) (lf 10469212184) (lf 1044939579503476798) (lf 86871553228934)) (node (lf 35738356162593) (lf 868442) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269275294) (lf 7517061210) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 7674521151578461880332) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 1117009263874179096) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 864791188308705334) (lf 56630687883331) (lf 56630687883331)) (node (lf 1044962122311188646) (lf 138000520839188) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3424597) (lf 909811792090447892) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 85771235835932) (lf 765696601867157530) (lf 13221601413)) (node (lf 3288719403) (lf 954848888681562140) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898132676) (lf 125351439925306) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 1130517867491098672) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 7516667915) (lf 7674701308757696561188) (lf 1302663)) (node (lf 9076653869361651925158) (lf 16643981370) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 1008918473831350348) (lf 16711950549) (lf 16711950549)) (node (lf 3416479) (lf 8560054936911655288840) (lf 3416479) (lf 3416479))) (node (node (lf 85232590957989897477251082) (lf 13422362648) (lf 7674737351848366751806) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 16643981424) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564942032) (lf 137998776573974) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309873) (lf 891789696731185164) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 1117018059967332376) (lf 15235063971) (lf 15235063971)) (node (lf 57729259987013) (lf 864791191127326774) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860044872) (lf 1130507970141470742) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490145) (lf 101166478606356) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205143287027277830) (lf 13690830855) (lf 7453340374375221149722) (lf 9740205143287027277830)) (node (lf 855780697969082534) (lf 1008892085552283676) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 778319) (lf 954868680159297600) (lf 778319) (lf 778319)) (node (lf 8121147479) (lf 1130525565414785092) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 112159515033676) (lf 855785095679164458) (lf 5436088337)) (node (lf 11584834534455803985946) (lf 125357748158536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12765561280206010400794) (lf 1008922871877861460) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 8560145008904202862600) (lf 3293453) (lf 3293453))) (node (node (lf 51129505521685) (lf 94565516541976) (lf 8560289158177139441734) (lf 51129505521685)) (node (lf 46734412161093) (lf 1116987273641410604) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 1130494775062216712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 8560081960708442816524) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 1026920777310191670) (lf 114912455614601) (lf 114912455614601)) (node (lf 13355929156955920744490) (lf 1130512368456482842) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3244399) (lf 1044942872669356052) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 828755799991205910) (lf 1335429)) (node (lf 95669055742090) (lf 864776894657544220) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291179273090748661770) (lf 900825483422728250) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925799) (lf 138001058660388) (lf 925799) (lf 925799))) (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 882809985133166624) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461298454544) (lf 1008916274136924232) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 892989) (lf 101164196724744) (lf 892989) (lf 892989))) (node (node (lf 83418980732527781374738436) (lf 136348770959450) (lf 7305793455477668479024) (lf 83418980732527781374738436)) (node (lf 4228309039) (lf 14227996756) (lf 4228309039) (lf 4228309039)) (node (lf 53332690034775) (lf 126450951569494) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 101164465160204) (lf 3375389) (lf 3375389))) (node (node (lf 12819095707) (lf 109958276907032) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1116987273641639980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798663) (lf 1130507969470382092) (lf 7986798663) (lf 7986798663)) (node (lf 3244363) (lf 891795194289242132) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 94567328481304) (lf 8560145016600784257046) (lf 2483101701)) (node (lf 130304007577771) (lf 7822320292945868685340) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 116555749425210) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 138001058709546) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385035) (lf 918834388870463542) (lf 1044957166320730144) (lf 385035)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 954875277229064268) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 792708304429383688) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 918820090991050776) (lf 909835988728627270) (lf 18143619768341)) (node (lf 1441187619047604256) (lf 15033253984) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14966964382) (lf 1035951066711900256) (lf 14966964382) (lf 14966964382)) (node (lf 3326247) (lf 6272586616372495335436) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919787536) (lf 7516897304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768226848774) (lf 100061329965110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 138001997414420) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 96760244731924) (lf 3490135) (lf 3490135)))) (node (node (node (lf 188423) (lf 85771235967004) (lf 891797393312579610) (lf 188423)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 126451354222650) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056403) (lf 111063023394890) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 954868679756480523) (lf 7453277330577507614758) (lf 1695903)) (node (lf 12953526455) (lf 12885606464) (lf 12953526455) (lf 12953526455)) (node (lf 16644833492) (lf 1026932872743518284) (lf 16644833492) (lf 16644833492)) (node (lf 3547567) (lf 7674638242969750470664) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 737304) (lf 8560226103384309628990) (lf 711654513434574986)) (node (lf 6644392003) (lf 8412535047308448284716) (lf 6644392003) (lf 6644392003)) (node (lf 6778806339) (lf 138000118751274) (lf 6778806339) (lf 6778806339)) (node (lf 3424567) (lf 7453223273088327909388) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 100066027552796) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 900819988549009462) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 1130517865746268182) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424613) (lf 1044931877552914452) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109960357789828) (lf 15301959780) (lf 909817289648668704) (lf 109960357789828)) (node (lf 62126769446929) (lf 1026906484464451612) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 1026926274868363328) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 1130531063107223622) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 116555749425163) (lf 1044936280029069354) (lf 14026940557)) (node (lf 4094124077) (lf 136352864600136) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 1035944469642133588) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 8560172030501967134728) (lf 3244303) (lf 3244303))) (node (node (lf 14765236378) (lf 100062672109592) (lf 14765236378) (lf 14765236378)) (node (lf 97926681079912863791333380) (lf 8265006130714777223212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304034852) (lf 1130507969201946632) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473729) (lf 7453340366678639755276) (lf 3473729) (lf 3473729))) (node (node (lf 10847144912193109417990) (lf 774704903854850076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035269) (lf 1026920777310224438) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742797) (lf 1130525562596212762) (lf 7315742797) (lf 7315742797)) (node (lf 3408241) (lf 999910174259494932) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p37266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434949529b96a6084c56a528f80e2000c096527380a246da937c0f908d64a3a142c285018949ae03c80511b61483e04d82810de2393640d87509747002c36b8e4c914f025423c80e28daf495c913827500d21aa416183290662081c19980d101be061c0d3819f006a07040e88181085a229c36b8e071bde366c70e8e3d1cb239540b584ed045e27fa36bc05f241e1b5c5d182270456365236bc05f0dad483e35481811b32386c6f68e051c8e392c119816b09da27fa453c1a301a2489c9378dd0801709d4034800b03a249cc00582750d4a229c9078187034e068c0cf834f06520abc9355293a526031294ac8090e1d32466498627192149ae047926b1c9a4a6c94a52a195ce1864574529f92ce4a7630c8968a53701540348078a4ef09746ea8e091be2017c08680f5025a49dc94cc70f252f202437f5295a50a37546be805f04ba03c47048df124ee050c08692938e024a468e5812ca41f09d4352920ea51f031431c82858e060a143abc6d30ead4a362fa8b52a517001c1dd52898bea2cda004c25d0502487c3a7800900be018c3628dd11bb61d048ed8217250f17d46ee52858112022c6f6528381f203c46c252819bda06446e8526d90321c32005c00b04ea01a4330926d040d491602f9244a4ff017c01f80ef028649f6038927b818a486e90d86e2a4f3133409952779baa399402f8477018949d613a806924e70b0c10352718ff21c6a5d1c263011611c42fa8ba3042e1d0c36486fd018a03d46f284ed1c2d49be0189241006a037c0d381a3085a374c6e68dc91bba378411385f509da2e8a005c661001649b616182a6914f1a94065920e8573084c3138ad083ef2a843138a9e801700c49208035003e1a9c13a808f24d609340fb83090652485c1988333016202b406f8187034e068c2178167085a002c6e98dd11b9637846e68dc91bba097404580f508ee13b411388a7243d002e353824d00be002c36b85f505722aea36bc263011639547128e131d06089c07a8477243d0ae62fa8aa115a62cdc17f82990cfa0ae43ae86d70eca0bd42768e27044e3962005ce051c7a37b47258e4701ea0974044810d08ee13b4005526b83b2088a934c34324cf0b0c1945265855e0ccc8ea526384b20184062921f0dfe0ccc36683290e72498615781faa4bf0ccc1578328a46f48dc39a525d832204b28eac28123aa07ea92dc8190e69496640d8716a4af1a9c1278253012609cc929525584a6494e0e98222a4a3120429f524f90321e3a926c46700c6065406286fb0dfe1b1436687ab0f26126428f83b88f431c5c367c81b0df9002e0aa87170e361b2436786fd0f420314005841ca4971c9c0dd5243821a017c92152118d4a4842924c32d01c60ccc23181b9018a486c39352478122058290cc6610caa019c03482db2431491608680c524871bec37e86ff0d8a1b2436687270e2e1c3c0dd81550a3e04ba920c19f065548fe388923d8ff21cea91dc12d00e248e6386923790321b8a91ac81b0e0d48ce217841ca44f024c9135231888e10a28dfc095237d48be369873ca45b013c03c47ed90421fb2915c2c5026948a639e80c50da61c0a913c273043d48962028800a44302449105223838e07ea910c10f02c9487e140921d818a1d3c90dc8190df5486606b80d90661485e06580cd06614856034827524270744103480180ca01fa36dc6db100148460668101241f0d3c196520d8d4e197402880530b21482e0298400865702440b2432986560374194476181be0cb236fc6df0ec107760ed81dd0cd148260fb82b88dbb1b7440a52078a1206c42a547798ef20cf2370c80b0dc220ac902c6730d7147ce8f98762a4070a6c15452018dc21de28ffc67d0d7147f63bc91fb905a1d6a8fcc66b0d2147de09382ba8e431c843dbc8110f6d1dae3e487d90ed547d63d987c1905a1f028f9c82d10151b6636c875f057547c63d987bb905a1eea052c51b014a06028f7c68323db049c268427f84fe06d41a0421d84e208728f5c5170c1e0e5422b51e98d1a1f562a484ab901e20443ea44a5894a033c25551e78cfa0c5415c51e58cde12bc26151e38126074c8f0c2730439477e032810100f14776032840f00fd476e04a847f06d210b28ecc6bb0bcd475e14191d58e6a474e40c874ea3a3032c067853aa39f01ac1e451cd8f2a472e3fc8710a3930f2c8e3c5a50b5219a28e2c0d501b600da8e1c6a30fbe204441141d583aa075c33451c180d611fc1e451bf890210b28dec40b00f546ee0328078a373144c23051b780ca103403e51b58c261ac28d9c065020201f28d8c065080e01f28d7c4990f1e46b640c87aaa357360c2768d86884b02541b184248a7311ec03583eb06c20f2a29ac53901be14d28d4c06508f60fdc1e5440180ca040c200807a884b110c23c8424a34f11ec1fb83c8a34b1a8c19d881f10421dea8d1c1f303da00da8d0c51b0d61467e28084170bfe467627886a30f82466e416881ca33319ac347857b232f20343eec8210fb9465630991938a261ac28c8c4fd09e5463e405918d905a20aa8c5c66b0cee1a420afc11702bd462633186590b65461e33591858cf21a428c1c4bb097a00da30ec60116a5186e30d861d01894606303827b0c81456614c830b05fa0bca875d1590b4643aa8bfc4fd0a3e45f625a84f087d3123c1f4468d8cd61a321f4c3b107d1) (ReplayFast.packedGroup 6 0x37ea908c0cb242146ae8d58d708a5f053c2978dfea4f3095c12c8e28a4ef017c7258e4524ee066493c531788e611bc98b534183460b141985339a6724d046c681691b214d060ba816b1b594ce66d78de502e2364a915c067034648aa994d31b03094c06709818b1bb94bee9808dc90312372a948c1871c0a06240c58ded24423742317d29100c21c0439d80c50c5e08020fbc27903ed49be10b86cf818a1b3c3a146c590321d020fbc00b0cba1954362926f0b7a4bec027805124ae489c0fb92fda6524bf46cc52fb8d8a019497d526f80ca49bc97dc0790196033490b82df065949be1fd920d00420194005865d0caa020406580cd019e485c19683cb05c6179c2da51dd80a24772366c54f0a751b16937885b264e1b14366847108ea4ac2366c85b264e49bc36280f50d9a35e40459336a4c70ccc19446cd812609cc10f8223044a00c40e0924124c602246b846c581ea1b140498273043e088c92b8027006200d492086cd2676022441d81431b911b36231846b08e211dc2168e811d0603fc0d380e28d8b03d403093390d9a118c235847108ea4cf497d86c50dc64cfc6ee81430c56259a99fd1db088e376c01d814300e14cf672391db1c894ce6045883b02863742366c0f500c2097406286fb0dfe1b1436686e30e724cdc6e8814300e2259c002862703f94cde030825d018a1bfc36687390df61b143a79336a4df216c030825d0016197432a926f260a4ce470991db0b7a383c23a85a311022d3499d86191c0a0ae490e533980c209740468471018a1bec37f86c50d9a1d3c39c93391c0a4cee0498273043e088c11281c124c54ce6030825d266f488c95c82af0c3e0ca499ac333050d4cce2148447085e00ec04e5331838e168c100532f90121ce2996cdd11b6a35e4995c14102594ca6119822b1c3549be032806104ba4ca403c80cb019a03ec081832d24ae364c70a8333244e021c937822b1c094ca6354801d009e014492092571b2606047008daf1bca05c411989dca64f068c992c2c526254c8e395932190121b9a989c06702754bee030825d0df61cd4062862f25714ac66c191db1b012e8e03092fa90b709740059313010a2e8c03381a3058a0ca4198833301a603841398e29026a48846f48e0303124c643548033085a36cc0bf8e3502d217d442d8a6d018a13b437d8e390d8a14ec3938541037902160428089011637a4714819f25614c4e07280f11aee0194989531f8bea38d298dc0fb00f12e8e00580099b9e017c98c825d001238a40498273043e088c1129257003e009c01881d31c06490470c80f5031637a4044927f243a35dc31c863701f601f471b840d1c7500260058dcf2616017c98c825d0116084470180f50316031437d86c50e4e1d3c98d82af0652485c1998ba300120a1c6cb8225044e18e431b808f1c3238dc71d805524e602b46bb8167263b050c0dc531b80be022c0c59319018a1bfc366870f025a04fc6d9531988e211d498bce3523b638ca98ac05f018a4a64099531381e203ac6bb922d1b2d4c2e083810d26154c46266853f1c714c3e07c80c4a61b20b43b14e7f8b32168c73f530ba48237a2984c0df0661111e04a91db085236842238e7aa60f165c6a8530581ea03c46b94c8f991e187c64853038c3e0a0a980c18b03223792726c7431c9a0a0a97fc6370b32354297ec2271b294bee01e8070a5f338d42d18e78a5ef206c378521da43a0a0a97acde91bf6168c8ed8df6a337194c351919b10094bce37d8741018a053c10d52efa5de1ae2978c66b240a4bbe351919b10554bb673d92e11d114bae07f92d980aa02b203dc08d00f601840d192e11c96065496c80c5243e1bfc19986cd06521ce415781fe80f7019c07280f901e203ac7248d7900f6366296cc1a325c2392c2768195011a018491082250d92031407280f901e203ac7248d791b324b641fb92d48d93089404680610dfa1bfc36486cd0e2e1e7439c81ff03fa0abc0098017242e0cc40aa841d01a6059c217809901663662974c08b00c2071c95c92e7842e1cdc972c81b0e8501ee02783f700f54a5e94b8738a5c7018495c52e1890614fa96fce351b064ae407891d6a5bb06240b580c5013a4b6e37d88190ddd4b66047804f01594b5e30c8c5c950b34d462f814d15094b56033807b25a71aa40278182a5a300ec369807503fa1b8c00b86c50f1e0eea918c47924614b3e23884751cf14a2e3cc86d5818a1b5438246d38e6a1cf436286d30dc61e5c94552cd8d9a4b2e37f80c4a5074a0c12e92851bda39147248d7908ea18e469a8c5f029e4b2606286fb0dfe1b1436686e30f264a2e9458074a58f03141dd86ff258b20243c952c38e6a4ae2960c73d0f9e1e5a95fc06100c638ca95ec08b04ba4af423586391aa234d462f821305061d3c36286fb0e6a031495c814f1bd14af671b8e7b257211d439e86d30f2e0eec1ab92511d014aee0e08222a573071c0fe5231811e48c295bc21318bd4ad61ab84cd07814ace2d183baa5630cac13992af8062088a956c06103f6488c0e08e3d255709cc11152a988e211d4953ce5523b6394a952c5f506ae13b42114ba3811608ac07580088daf476c73e400b8016495c91386d7174638fa93bc107021a49046f64ba380161b5c13a86a501162e8c1a78329065a0abc1698187034e067c6ea8e0924ee36e609f8db8a547)) (q (ReplayFast.packedGroup 6 0x1e3a9f3c0e727cd4fae13082571c9d484e0b383bd030e017490993e70f1e4fa60949373030e017437d86ff10322024393870f025a04c40848daf0a4a06ea9f3c147014603bc0798e151b2648c49f2c5f51c25484e354809703091e3e13180c4877b4e9409493730342067c0c3805d1ce2385c72580ef0286022c13083bd018a1bfc404870f025a04246e343bd83420c462388e8323b611d473e4129a6e602fc0d0819f030e037c06e80d701a2017415783111c7239c470b93a501de050c725808b04c2484c713803f038a49fc03886e310321e3c36184711d06476c2168e7d006a0d441b1820f003239dc2ca812907b20ef29edc5f51d050c469b980bf033e061c06f80dd01a201749ed93ab1c5e380c0a1931727c64f7c714935904460894018803502c610b40b38e35011a0c4440d86f10136365c11e8e2b066e096c90f43118dfa1ca4062831103714f7e05f9317033e38bc9d581470146061c02e808b04c2031437f88090f264f7c98f53e3807a36ca9f0c05d00820f9403953df817e4c5c9b980df01a201748ed842d1c660d441b184cd07720f6471853db88ee4f6a9eec337050d4f6e9ed93a5055e4dcc0cf818701be037406b80d100ba081c018803502c610b40b38e131cda391c07781430116098406286fb10321c9c18a81b8a7b74e941579373028e028c0cf8187011a17d47208e0504d2484c70dd27f1c35484e06e80d724254f661ec83baa7af165410453d58a8a127a9e9c33305254f2e06e80d1244607ec95d8dd0817f4dcc03693d3017e03bc9828e06817f02fc9a981872796099491d938fa71e050c6d7528f81ba034491181fb2576381291dc05d251e1f3c39e81fb0026001491d53d3817e06840c380dd01a201749e5826527aa4f4c70b8143251e1f3c39e922303f64aec725528f80ba1bac389928ea7ab4f2c13280bf030e037402e80ef01ce364c11e8daf1c0a05040849223247e04b29e9c6b727954a5e94b81fea79702fc0cf81a1030e034402e93511c1639c4077814300e21b8c373881910121c34395812d0262041c29293caa7a30c3c5e053cf9c26476c70753cd8e5a1c440c380d100ba050c0968131020e147c9e5c16302ce06ea9e4c7f90ee54f1e1218290817f02fc9b953c5863623229b9d353033e4dcc6eb53c386664f06112828ca77f08f46c753bd88de11cc6ee91db1bb502fe0cf80dd01a2017415a93511c1603bc0a180710dc61b9440c881b0df61c3437893bd017e096412f8e4f1c824d6411e8223044a367c018809b02ce058a9dec19f1c16050c07781a11ce2061c02e8dbb021204bc2668e6923b639b4046846f01894eee72782b51ba54d6e137935aa7734a5438c53b7a6c630b2929c7cf0e91387670e8e3d0126494a9d1c1d327454ed603381a5026d1e2640487888f331ddc3cc423d811e08f410f53b3a5b603129d8c81b275f1bf406247a185de03143d08152a35b031424f91ad0df54eb601e805d01de05a40399349a69204729d5c0ef1c054ea608581091bd24d4c6e753a79c7a0bbc72753a581264e0a6cec16702d64b646ce53a3812608ec110538f82824e3a9d0d323037149d60e89274a73f0bbc0a94e0181de039c7038e0125b2364a6d8c03b007a36c46c692d91b6d4e76086812ca73713f425a851f09e54d2e034934aa733067c137832ca72f022c10a5375a6ea0312407c66b101d4e56417876590421d929c9c05d01de062c0dc812d252a1caa9c8c7f90e8d4d369a9934d1b564e3e0a28dcaa71b026c9c5c7490f9e1bda9c4c26d05254b6604780fd04864b629c3c69b0ef91b5636a87b0a70b078c155538383b209c411153818e9200643e786d0a6e74d4c9b9537f84da081a347c68f26fb1a8c4068821103d486e062921b00e54dee02882aaa6f300740279377830a058a9bac7f90e014dce0d093718d6e37829b6c66b26e11b7636e87b8a69709b490953298956152a42dc3430651203e339868e8f87216c7154779905e1d8e41087c28eb74d3c3b1882d0ef11a6e408880e8d231c0c06241619be64d4c6eb40a395a61a940518309061e0c6c5738abb05be0d2a051c8870d524db40518de526a6067c92081611b9636bc00e81851106259c98d81411ae5028e4b380a326da220c44386a926e64dd40a28691058a37246b7819f2482058400e93288d234dcc5698abb06520a6433e82bb0eb61d74416882110161d9417a869b0d224d2a9bacdab26a636b29b9cdd51b734d4c6f8482b8f7e1f6441940a3a6da2cdc05183330652259c6dc8b2b0cf614ac35c882b105a202c8c582e116a94dc634884b109fe203426287b590421ed2051d36d15ce028c9b7c6610551028e1a180a326de4dc49a540a395a6220c17f8301154227cc92b80a3014e01e44b38143027e35b29b8c6730cd61d8c416880b0d214dbe569934f05be2aea9b6ce0b1be64d4c6eb8dbb027e259a9b2c2231c814d8e199936526c5474e3a091d305014b9e9739222a6d74d9461653698d6e37fa9b3c3431be14d9618d830f17ad480619d92010ec54d8e18a8bc4a6c319ec29286b8a6bf111c736535d88e239b29acc09126b14d6e0cf8330a6b3088410f803101ba0caa9abc1c104414d562e19198a6a706749105351807a36ea9a7c29906360bd29a6c143028236ba9a5c2e516a94d26383881b0dc94d1e55093458c322a8a9a1cded0bea) (q (ReplayFast.packedGroup 6 0x1d3c39c828703fa185c2ca8c8e9b3b00247288e17025202fc6f28d9d017e379404481871c120d0c70380f11c0e11dc99d93371c092f4600480bf17a2394470f8de49ca3069c7054e1f80122f4470b83331b3a382a6d6c3cb07a601d2403c821100e194a6cec12900120ca4157826700ba04346ce8e1309da11bc044818701be035c036928f0e7a1f3c38186d10e261c74062939d0266055498280f300de13340b38e151c1e38041f981c307920d4400c4d9d830e037c06e80d123b610b47078035099a088c0998e050e22097c91e922297a304a409186610caa0c2415a82dd10b70c3c553470d856a09943864755838e0bbc11282148e1b02243aa8e0f0e1a4fa470a470d830e017407984670e191d56044818700ba476c70985350832153c70a80f30e1b031437f88090e724a3a37ac315177d0c6618a93d0861b2f4418d8c268253002470140858d6e38ba004c12906320c340048085055e216c7164085801204a418c830d034e38e498b930b010a02fc6f4814301de061c06e805d273a4e4c388816b0ff2365c380823d018a098c7144009863204a41868123001238aa186c1a7028603bc02e830d1b3a1bd4395872d10121fe4373870f0e721c043aa80710286061c02e8003025e050c07780df01ba035c02e807707a61c3470e8e5904be4ae42668595079e394a386c005000203bc02e8e1e8deb0c340d3814301de061c02e81bf0372059c37a870d0e2220643fc86e30e9e1c0439d807100720004002803b0082387c72c85451b59387e0c38259050e031431081fc9b5b032c0688d9b1ca24fc472b46f5830e03bc0a181b9037e069c05f805d0dea37fc292812f021236b26cec30d028603bc05f818701ba034402e93a90dc61b9c40c88090e1a1cac3a981bf03721bd46f7825905020894113821f1bd91bd60d38187021a05a409785251b8d0c3618682af034e050c07780bf030e037c06b805d10b637c47328089021a1bd470f803f03864ea437186e710322024361870d0e56006409781bf06a213342a28e5d1cc60fcc1e446f5817e37c4044814301de061c06f80d100ba4e8c6ce8e3f0372490c12f872d018a1fe4234846f08e61bd49998e60a75301749d443198252050c07780bf030e017418c93c724264fd46f98e4f021a4e749c9870d02ce05ac40c93ef1b3e1b8c03992d9007e38829fad3c7030e050c18c80ef04ca48ea9f3c619182d4f1e18c80bf0252050c6f4810d278e4e4a93dc2ef06450c6609180bf035204a493d8de91c5e0c649e3c1691b650c669e38d97017e37a4094814301de061c06e80d103724c64396831905de1fe47148755043e08f411282811c554f1e05f8de9011204a40a180ef030e0374068816b03724c6439682ef0ff238a437a821f044a00ec04d5319821a02249e68152a4f702fc0a180ef030e037c06e80d700ba1aa435282b51be64d94044810d24f6059c0c093e703720d34395872d047a20243fc8e410d961b9c387870104be04bc062931900e600641e983ad06a20f2473453198196037401f93c71c4149ee05f82b51be602249b280ef0246061c06580d100ba4fbc9fa8e6f27ee00e401d803f0082367c7108e67015a02bc96c822508924eec736825908ca487a094c14301de048c05f81870196034402e833302520abc1949319056a37cc04493e727de4d949fa8e6f27ee00e401d803f0082367c7108e67015e4b6422493bb1cda0964232927b00ed4fde05f8df3021a02240a180ef01be035c068805d00e61b8c40c86c300320d442168e6d06aa0d5c7338e6907da0f229fad3ef017e048c0d4814327ee14d42a093f4a7ef032c0688039007601046cf93f11ccd4fd605f8df301de061c02e80730dce202439593f303754d9606e80d10382071c9b253ef824602fc9f781a8a7e705a46dd53f1889e02ba9f4c54f0a694f9e05f82af06520ad409181a9028603bc0c3816727d206ec39588090dce4f9c9f7c53527de153c73753ef87a6037c06b83dd07c639a473393ed86c20f229f4c0bf055e0ca4091937303514f9e0a180ef27bf017403b53cd8e2e206c39493ab83764dce2a08534a6330ccc09482af06520c547174129828603bc05f818700ba04a41868de901124e74386871110321fe43718701263203149b98e19275300fc038537381de032c068805d00e200e401d8d9725b202b4715824124f10ef601d83bca427050c077825924750ef60b5809a825304a4186c14301de061c133923a82531aa405f818102ce050c0778123030e037c068805d1bd20224086939d0e1a1c4438788190ff2202437187010e32054c0aa81291c6a476c2149231089238cc71b8e3107ba010403941298112061c330865509da38e40d382dd1c5e4d8c1868419018902fe06f80dd01a2198432a9353033e068405f937302520ef416e93ab1c5e38e470193e327be38a49ac8223044a00c401a8163085a059c71a808d24260cdc9e88e2b279a08f43fc8d970dea026a909c14327264ea46d943bda6e606849d283bd271e11dc909538f8d521a940458087011a38146cc8e47267a48c426685571c9215144825213a74a067c0c3805d2426390470280ef04d203149b993a51c0a050c07783bd0252061c068805d0dfe2024387812d020e058c0b393e8a4274dcc9a9938f27ce04a49b9818701a201749098163020e04b438887f90e02) (ReplayFast.packedGroup 6 0x106c10d53bf817e0adc6f78009274a38f417781871c0e1adc72c81a51ba6050c98c81691b6d4b2635b8e58a537017496442b780ba02fc004929b00164e946ab8e0b250a061c9df8e050bea2f5c06286ff10121e4c5eb80df01a201743138e1323b610b4707835106c60eec1ec8e0c85670adc159919aa77f028c9df8e04a78f1adc72553bf85de2b4a9afd1db1d054a6e00493a501be034435286a700160d346ab929b26be4efc19b8e411cb618dc73993c7006a0744216824d1cda17d455053c7801202fc6f993a5250a061c06e80d700ba082410385ad055e0b247348dd708ea050c95153bf8012002c352834d25364d7c9d28d57017e00249d29285030e0174311921ea6bf09ec950529b8d4a0024005834d274a02fc9af929b190630bc64982131bda390435b8151029a0c6c72581a51ba24ef60a19392a5374e9419b929b1c814d7e00493a50016355c352834d017e061c02e86a90d4e4ef419b935f1be6025c0b58181049e281a9ded285050a18ac649535f81be0cdc9de846b08e211d49af53bd817e00249d29285030e017490e533f82864e72999ce71034a375a98bc6fb01894c0e9188e6ca47b0cdc1778b649aaf4fac12d8e40991f4a146f681c724510c468ed8e68801300240d183110c37099c1348e2e877b00fc0f243119aae00240d1861b017e0ef471c8e711bfe323c72582ef062248f236bc6d71d0548f66478e4b038e02fc6ff8089030e037c068805d018a1bf437f881b10121d0c3c9821b0bea3a0c8ed842d1cfa0d441b185a327b239da647c0bf1bfe02240c380df01ba035c068805d044600d40e081d3085a389c741803f08e248a406285950b461bec73e88191b590ef66ab800903460ef4647923d010a4c0c0d186b726c94c0e23b818700ba022406286fb10321d3c0d192290d6e03740688e411c9e087c1129302a47b00240d180bf0d6e37ca647c6a50012068c1de834d08ee02fc0c3808b247a37a46f98de51bde071c19b8c8e877b11dc6ab80bf030e037c068805d077a028c6f49317250a37b49a180c50bea476c21686ff25ea37dc1a88363101237d43c993d8a62f02fc0c380df01ba035c068805d044608f401a81c11b22021c01d80c524521bec2ca85a3103237dc6d6c6e31b590ef600481a3077a1adc70543bd88ee355c0c3805d0112031491e86fb10321bbc00481a30d6e022406e80d11c82087c11e8225077a367a959c6b71c8148f623b8d57030e017404480c50dfe202439c87930dfa206c3ce87430e2e1bec40c86ef0012068c06f80d102de476c214842d085e0d4491e8363090e48c4959933f262e36840b59332a67f02247188d97008205ac04e531780ba4c2e2d192b8a56701747018e0f1c1a4a3e2d193d8a47b034406f8009034611dc0c3805d0112031437e881b0e2e1d0c3ce816f085a0d448ed86ff10121e4c91e8e031c2a383c1ee92b2a47b002406880df034611dc0c3805d0112031437e881b0e2e1d0c3ce816f085210bc8ed86fb10321eac35b8e6f1cd215141ee849882df022423b81870e1a1adc71793651ac639b427685f5189a085c210842305d60bc4359816e8e1b1c347054de38bea31326abc0090346186c05f80dd01de03c407380f31bca382c70b8e071b26385411e92311c0a1c3670982ef0bea13b462640098c36002405f818701ba034402e8dc91b9e3784044870d277a355c6e88223006a099c6f1922901e2039c9df8dd29bc7037c06b85950b4616646ed8de307f20f2a914d22903f9355e0048dcf04be186c6f093bd0e1a02fc6e480891aae061c02e923d1bba13b42fa8c4d0d660bac1788dcb01de031437e881b0e2e1d0c3ce82170842108c0b7c60d002a0d741af919b02de055291ec0bf1b9202240c380df01a201748ed842d1bb60d441b185a31bb20f641dd879310121bfc06280ef1b952f4632e8655043631743a185bd1036476c37e8ddd0c5311c4062461b801206946e781a71bae372c330865505ba186c9b183190e1a02fc6e4808904ca03bc0c380df00ba18a439e87cf0e061bac062841908d611d499f8ddc8c53099418a81fa8c3700240d28dcf0e1a02fc6e48089034e375c1328dcb01de198432a82dd030e017430d81fd0c52374c2d18ddb23b6377423880c50df61bf440c881b0dde1d0c5e88dd105de36762fa821a8c531c3405f8dc90112375c0c386a504f20d349b58629191d1c3606e80d10382071c1118dd08c37017400481a5034e375c05f8dc91b9e372c077870d01120994330865505ba061c352873d0e6a1f3c40c87030e9e36749dd834d050e186c9b54d9d834a00246e580ef017e37240448dcf034e375c132818700ba1cf43e78703018a1ce440487450dee2f446e881c705de18ac10d4bd1817e06946e480891b9603bc06e80d1043e08f411283bd1b1d1c360448265030e037c06e80d127961cf439c87cf10121c0c3b880c506460bbc6e88223006a10b4094c4711bb900260c380dd00ba198432a8123001204a45e88d9d0612099415a82dd247a4c2c07393170e1a4a3c6c98739047a2024702877124f54c5e1848123017e06a2985c187056a099491e808900ba4a3c39e87cf0e0603145ebc47108ea4f3a386c2b5247a0c24352834d061a1c345eb5243844a087a91ec0bf1bc936766ce80091c15387e2fa8e40991f099c02e80f1018a1bec37f88191012)))) (q (q (ReplayFast.packedGroup 6 0x476c0b68e511c26106c2fa841f043210bc04c82250166364a0b6c14b0a0605340d281a7030e01740b681691b56050ca04939d096a0abc29a8541037e49142f585f30bea39b46b282b2a48b050c05f8009274a4a1402e821b26c600149f780729c37383c0b48dbe9b7b02fc00493a5250a061c02e80c50dfe202438786fb10321c9c15b8e411c0a37449fb92d91c3506a60a480bf00124e94942818700ba1e3c9df8dbd0352098c06286fb0dfe206440487270e1e4a949228de124be385a922d2a500124e940a4878f017e36f413193bf250a061c27693f123b6384c9228ddca7e3052405f8009274a4a140c38e0f1bb649160a19244a54b4a9405f8009274a4a140a493bf030e01743c78dbd04c6031437f88090e1e13b49f891db1c2605a46e153f18296061c7078ddb0a5650226dec00902924efc9d2878f017e4a140c3805d0346359c1778261018a36f437e881b0e2e1d0c0a9801304364f4e35b8e7d23b64f6a9dfc4771cfa11c49af4dbd8292068c6de92a59c2e05a46e34dbd8d6e359e7348e7123b613b4736478fa67a13b47254149817e00249d29285030e017423a81491bda36f43c741498292359c6eccc4d0c32313a6b3c149254a359c0c393bf1bb2069c72893d91bad37669528475017e00249d29285030e01746ec80c504c6502c0868dd09bb337649dfd2a508ea052c9e981a728164fc20a4c149254a359c23a80bf00124e94942818700ba4fd49df80c528264fca9dfd2a51ace0adc05f8009274a4a140c386fd10361c5c0aa810d277e375a9fac149254a359c23a80bf00124e94942818700ba05449fa80c52816504e0d3941184c63902a05c009274a061c06f80d100ba098c7028dd11c96133427694091c8e1c4421687f906a20d8c3ca83b907b2390a9facd67030e1bec40c87271bb214740d393ab9ca24ccc0a193aa9bb31bfc404870f0df6206439392a5056e002405f818700ba06a49348e091bb2497e0a181b924be4e726ecd2a508ea002406f80dd01ae03446f084ed1bba10b49fa83631bb14a966b38475017e00249d29285030e017409181a32666390413180c50dfa206c3ce940b254a39b2a05c0bf00124e949428475030e01746b38e4104c6031406f80dd01ae0344a03c42d27ea0d8c7334149829a05249e981a727a6068c00493a527e24fce1318dd11c9613343168d08a7e34f4c0d182b7001249a423a80bf274a4a140c3805d018a1bfc404870f1c123754a0484cd1cc94f4e6b393c3a7e6382a6b3c475017e00249d29285030e017413480c51ace36f29b8d285278605640869370a7870bbc9e34dbd88ea002405f80df01ba035c0689401085a4fd41b18df49acf02fc00493a5250a11d40c3805d04d2031437f88090e1e1bec40c87271ace36f4a058e049b7b359c05f8009274a4a1423a818700ba09a406286fd10361d0c38b82b70196037417781530026085411282909b6310bc2144d67817e00249d2928508ea061c02e8269018a1bf440d87430e2e0adc06580dd01ae03440b38d67267236bc17793c302b2004c08582151b7a089402b80ac9b5f501c7024d6782ce0adc13c8d67007e36c26b3d3d3017e00249d2928508ea061c02e8269018a1bec40c86e30d521a949f885410aae06946b38e151b9636bca06c3dd028201ca6b3c503029602fc00493a5250a11d40c3805d04d2031437f88090e1e05a4a068dab096a4f4c05f8009274a4a1423a818700ba09a406286ff10121c3c37d88190e4e1b8c0b68143273a01cc0df82af07ba4d8c7248d670bd617cc15953f18a6a4fc2a07c141025d50360b48dab281301740a1812ea7e305349f881690d6e371a9f8c009274a09a41848475056e02fc942818701be032c06e80d701a2381470b93c30e1a38341b1842ca7a702fc00493a5250a11d40c3805d04d2031437f88090e1e1bec40c872727e250049e98e052812502e98c93c6a81300249d2940782d236d29e9d3f1280202fc00493a5250a11d40c3805d04d2031437e881b0e860bbc9e98215044a501a9e9d3f128020bbc05f8009274a4a1423a818700ba09a406287010ff21dcc15b80cb01ba035c0e08269040e0abc9e98322a80f0adc06580dd05215016106828d055e0ccc19153c380ba031438087f90ee61bfc40487930dfa206c3a183d906a60eec2ca8209041a0704157821527860c8aa01c1cf039a18348cd540180124e9405f93ffa686028a9fec5f508454fee17693f985d2466a98cc0bf00124e946f6818700ba4c629fbc009274a381405f8ded030e01746cc816b0d6e392c98cc1a51ba2050c9ce9319061606e29f8c475017e00249d29285030e037c06e80d701a20174214842d088648c421793f11c8609a49fa80c4a7e300d435b93f0a7eb1bfc404879306a200d402e83d927ae0eea9f8c0bf00124e949428475030e017413080c50df6206437793f11c1a364c020933901394fc61308475017e00249d2928500ba4fc40d28dff1cee4fd46d453f184c211d405f8009274a4a1402e93f11bb2363c6e493f580824b729f8c0bf00124e949428475030e017413080c50dfe202438786fb10321b8c06e80d702864fc46fa804107b201ca9f8d39d27d30abc10353d982864c628d6c54523594f467288e16a79f49a473253bfa4d2375215bc009056e4efc0058e4ea7970c1c8cd441b84c20bbc00a801702b2) (ReplayFast.packedGroup 6 0x128c07780f101e64a94623ca851c29128e15b86b704c604d48ed8477032a022402e80c50df61bfc40c88090f564b3425193ee8f871f0c71644a38e721e4c13180950012148c3c78c47084a11e4214842d00520d440718e310946189c30f8d40a7df39a471993371ca54b3623b8089032a0adc35b826300ba031437f88090e721e4c37d88190f5604d48ed8009150a4b349ebd1db00121e3c9a0ce69065a0d0c72e52cd988e39ea92fc0091ca338bc92f832c9c030abc1984a85812a2a12623c2630012017471b8e6f038e168c19882af04012a1623c81051c0210b23c7c05d07ba02542958523077212641a8842f08550ade09a8477032a022400486b7056e4e943c78e4104ea0cc419680b9055e0b4c1998dd11c0a043426693bd262a05343168c46856f1adc09a809508ee065404482b7150a038412a827304d610b46b38e2f1c9e0d8c2d180f11ca2399a542c2b7026a002405c8a850c360974133832d1c56497e1a18e2c950b02541118035085610bc2168479043e089432a91db0cba16f423b81950112017406286fb10321bbc3d593d927ae02ac291925f150a127471b85a31cf5497e30c861f25ae053454142b78d6e04d48ed8477032a022402e8e291c82099c15b80b9259a49da15bce2904ce1e3c09a809501c210a4216842f06a20d8c15b925ea4ef1c3c0048331055e49dc6e893411c7d4f6e2b981f4a54b4a949188e568173025400480e501e2039c07980b90446009c07184791cae08f46d353d98076027a9ebcda71b2e36841ee8dad8b464a6a09ac4ed08ee065404481351b5a391c35b8e6d04ea09bc9e693da9b5b04d427693d8826b13b409a8e4704c611dc0ca808900ba36b406293cd81de384a6d6c4ed026a391c13181950012017437f88090e1e1ce435b8e6d06620abc9e693d71c6904d62768477032a02249f781351b594fbe07880e71caa08f46d253db9c6a4cdc72a53d984e61adc73653d785a606a499f8e129b5b01740499383044638d401380350382074c1338e25018a00fc37d9229103216546d692f8a79b0174911413581b603542768477032a0224004805d2706088c71a80310382099c06286ff10121ce40fd82af026a0cc40d482b51cd94f0e9908744a703119402e835727014eae02e938187ba0eea732c3431cc904a602e9383044638e40e982650252389a981c05d08e64b3471852a581e2039c6cd4e3180ba1e4c39c83bb07b24ae4718525f89da0654044805d01724cf472180e7007611cc1ec80bf817e0312926c7ab093539461ec929a9b7b024c11180271b79386e115923c9b7b1a9c049821f0446038c0e98dbc9c1b01740e08017038e0eec9eb8e349c0300a40714dbd81fe094a386c59524510ade04480f307ba4932094c0c5007e02fe37f932100e9002605f812901ce03cc0048d911bfa48c4a0041579b5248c474441499ce239bc6cf84ed260502e67258d991c9213b49188e46801304a407880ef0012381c05c92691c1102e609480ef01ce364c0798e152462384c00493a51c0a17d470580b905de0d546268e0d082a113c61b40b9825203bc0738d9301e638549188e1300124e9470285f501e202e405f92850d52382c38682ef1c2e06946e5810d029205fc700414980ba00fc0e29381043504a605f8149025237dc8ed9400825304a405f8009274a4a140c3805d056e069c0d293191b7a497c8ed8e1b02ae1c5c40d86fd278603120abc15502ae04341778dd69c3700240a481a7263202fc9d29285030e017472892a5018936f615b81a70252052406f81671b7a386c9d591db27874d74177862b18994eae70792cf08d605ac2234e1b82ce36f40048149056e069c98c81a5025202fc9d29285030e017406286fb0dfa206440d86e30e2e1d0c3ce8e1b23b64eac086815905de382c73693ef02864ff40038072a757375c6ee841b27f936f60048149056e069c98c81a5274a39446de42b780124e949d5931904c60adc9dfd2691c7d4eae00482b702924efc09480bf274a4a140c3805d018a4eac93481a3279a4f0c70491db017e00249d29285030e017406286fd10361e7437d88190dc604a46ea814327b24ff473053d981be035c02e8351000e0f241e98072a79b052472e53c380124e9471f53ab8dfa206c3ce8717250a061c9d5815702aa00549b182ef1cd2476c9fe8e6ca7574d8c9e182ef1c3631348ed939f8d6e4f6a9b1d3c71c811c1638280c4a50f1adc7414bd78a060bbc2fa84ed09de106c10c821b083e35a435a8307280506a66f084ed1bb905b635b8e7c8253052400481870352069c0d2816d26324a1c9b1925f23b64d74177812927b22f5a92fc1a5034e052405f8009274a4a140c38e0f1bb6497c0a193cca6c74e94728531984c64e941348e40a50f05b40d481a5034e052405f8009274a4a140c3805d018a1bf440d87170e86497c8ed92a52632054c009810d250e086a98cc1a902da4a9437d88190e4e069c28e818705de4eaa952c6ff10121c3c37d88190e4e069c00493a51c824c64702525f9bb63914734810d273d05b60b68bd70292037c0b4816b08d611c42238dc2a48b20243654e5188e24cf20b6c1a9034e00249d2816d056709a4a08416d8352069c0d2814d02ce052405f8009274a4a140c380cb01a2017406286fb0dfa1bfc40c881b10121b8c39387170e861e743878dbd1c36)) (q (ReplayFast.packedGroup 6 0x467c9fbd2e11c1d4fd615a93f38bea2f129f7c47d090639ea8cfc3bd01de039c0798d93011e03c470393cb05de0394004919f27e24fbc9188e14a7e301a413680e2a33f02e4240919ea7df0ea432e86550b7a384c70185f50945167674085f50b394f2e702823d1b25369e6d3823d1c91467e1de80f301ce03c405c847d1d02395c6d3823d1c92467617785f515a5073638b87430f3a07322cec3a90cba19542ce8e36877b02e40049251077900a604a842d06c600a421486a704da2a1407180fd23710ef605c8009077a118c29f4d5b866e30b21dec3bd04c2064c05c80890012017406286fd10361c5c3a1879d1ab607349708e78826b064c04481349ab702e40048d5b0a7d38361ee854f1d0135763a187170112005400b835902a6086c10a8503060e17ac8ce4d5b877a0984044819300ba031437e881b0e2e1d0c3ce81cd1aca357403486ff10121e4c37d88190f560bbc05c851d01c211f474083dd1c1a086c10a82251aaa395446782290c720eec24d8359233d3556067841b81c20a420e7c541093d073617782610326022427784eb083617d420f821b11aa0864217860d002607140e781cd044a1ad40a98167060e02648cd8d551ab6015405a4d5d87520ef413080890326017406286fd10361e743a1871705de197432a85bd1aba3a2e97c8c5fa5ae317a6aec655075219742de82ef04c2064c04484ef09d6106c2fa841f0436317410c860d0026071c0e781cd0b3e054c6ae93ca9ccb0f749b98498877b02e41de800924a10ef605c80091cca09a40c980b90112002402e80c50df61bfc40c88090f561e4c1de93a51c8e3a2c9e7d3cf27af002429f53cfa74a11f47248e2387ba4e0429a85410c3e127a1dec0b9254a4f3c05c819301120ef2397c00925c238ca1dec26900ba031400492cd0126002410f8223044a07040e992e10df6206439783bd1c454f3e13481932607022402e80c50012365471292cd81c214fa712c0930df62064397821f044608940e081d3077a38626cac09300ba00242d1853f01c2088c0a5c1c124510526049808900ba031405c800904d64e8c11e821f044608940e0814925c239e437e881b0d8e1bec40c86ef011201747118da1007e052a0a4c08900ba031437e881b0d8e1bec40c86ef1b2a00fc5eb8e351b2e0d5c0a44bd780ba2f5a6cac6fd10361b1c37d88190dde022402e8e251b2a0d5c01d81498292026a952c2690112064c02e80c50dfe20243c980091c8e38a473b8e8ba5c2391273bc0090b464e047138e489ccb4b849674e2788fa1b320e5c2b52475055e12d82651c5504d608682b5262902e609a81cb23b639f405c8157027639c4158852f8a5e098c23a808900ba071c5ebc5a3245104ee0ab808903260bbc09d415781ce03cc0ab413b84c62f5c8ed8e7d08ea025402e80c50df62064377813b1cb24a6c4678e89246211e49478da8919f18e43138c608277476c5eb8e7d08ea098c02e80c50df6206437f88090f261ce409d80690dfa206c3a187ab001209b45428e89119e4eac2ca82090382189c10d48cf84c602541a880170856086c2178619093504ee1318e7d0012017432e86551c7216f40e385a30402233c15782b50276378205cc1350396476c73e8475012a022472593831c72099c2d180b9056e39c40c98e26817304d472581cb01e202e41358e589c4f2f5c8ed929b1cf92f5e8ed8e7d07b20f7473b84251d11072e09a81cb01de385a3c7c59718b918ce30f8c608b4338e432e86551cfa16762de84a38b46317211ec26b0479072e09a8e8308e2072c73882b71c9617d4251852f9c724f3c00544a3826a0adc7258089028e0cd472c93370a5e2b4a19ac00904de399419642b78112002402e8093270609cc71c82230662099c0e082af03f61cf43e78703018a0ac60c48e16839704d4238808900ba064c13480c50dfa206c38b87430f3a072c9d28e4b0bea0bbc5eb82358436004c0a941cb826a11c4044819300ba09a406286fd10361d0c71c81cb1c9617d417781c70435072e09a8e3908e202240c9805d04d2031427584ef1ad20adc72c82350c7218cc31b8e891d160ac406680e1039639f41fa84a7085e0cd220ac5f123350cd623880c50dfa206c3ce86190c3e107c00b9228839711c4044819304d2031437f88090e721e4c32e865507520d5c2d185bd24520f040ff92d70392072c34193f88563024c004805d044636f40e0847b2452168c73e4235812609a406286ff10121ce437d88190e9e35a4143921d066a089411081c103a648a40fd8e270b421674158823523350ade04986fd10361b1c37d88190dde04d4044805d04d608f410f82231b5208940e0803b02974f6404d84150293052c00c4135801204d425186b7056e03bc07380f3029209d4623800a856f0adc09a84a30d6e098c04a8477032a022402e80c50df61bfc40c88090dde1eac3c992cd0016393c6b3878f1cde4a940a4528f84564a3a966c4770112065415b813509461adc131805d018a1bfc40487930df620643d5800904da2a149eb8e6f24d2398a952c22b08f24a3e6d893d89c63033c14944a3826a128c35b8e3101e2039c079814904de4a92718c135056e128c35b809501c210b41b1835104aa476c23b81950112017406286ff10121e4c718826f27de4c0c2d187c29c6301746b38e2f251e399a251c1350012) (q (ReplayFast.packedGroup 6 0x38bc09480090a7e02e40448483090239a473685a306ae4e049b884298f22107640d879c829311ac0948009029214fa1dec09304d6038a1dbc095085105260c981290172022402e84830902186c06286fb0dfa206440d87ab0f3a05247198e3506ae36bc73241498112064c02e80c50dfa206c3ce87430df6206437784810906038406a80b902920f7473c83bd084210742fa80070ea90526044819300ba031437e881b0f3a1d0c37d88190dc6120c24080b9029239e41de83b70839052604481931b5904a605c808900ba052409492fb1cea39c47178e69032a01ac8ed8e6d0c36031437d86fd1032206c371879d26e20d4400b83b707a61c341e552fb88d2119436b4e758252052430d816d2506476c044819300ba031437e881b0f3a02e473a92fb26824c0a97dc3d300d602240c9805d018a1bfc40487390dfa206c38b80b906a2005400b83cb25f6056273ad1db0dfa206c3ce80b9011239d49a091db26071bf440d879d0172022498153f98a4a127a9dfc05d018a1bec40c86e300ea00149144129829202e4044805d01aa038423181291ce2358c734819523b639b430d80c50df61bf440c881b0dde1c5c3a1879d26e2001c00a801706ba0d7c0ac815506024efc72082f10bea085c21086b30c1a10cc8cd53bf847a087c6cf8225086e027a9b8d3fd083a390421b823d1b3d04a623181490172022402e81930c36031437e881b0f3a05b48ed812926064d069fe9286a6071adc7418e4b083a08f421b8da88253052402e80b908c602240c9861b018a05b437e881b0e2e4a0c09483d30dfe202439c80db06a2005400b8159079a4bee2ca831b04014a0e35b8e388253476c37e881b0f3a39d40c9846301c2035405c80890d6e04a474193fd1c9539d637d88190dc60eda3aace45047a087c6d08225013d0ef613280cf01aa02242178431086e39d46d0823d00ae39143aa80b0876f017494141498172022402e865d0caa0ea423383dd0292186c2de83b71ce238bc0ca85a3018a34cc37d86ff0c32206440487ab0f26127c29283bc876f052430d8467011201740c983b7018936be9fe8437084738a411e8d96876f017423383dd07521bfc4048793077a1bf440d879d0e2e1bec40c87ab0dc6064c32a865d0b7a0edc04a8429085a10bc1a8849b0c3e4eaa1dbc4870d4a1aa42ab83dd08ce0ea405c8089076e4eac97c85a3084638e4701861727a90ede05c808900ba001c00a8357076e01cc0aa8e13036234a21dec3a907720efc1a883571c464be20a4c3dd08ce0ea405c808900ba197432a81491ce238bc0ca861b0b7a168c0628d330df61bfc30c881910121eac3c9849f0a4a0efa0a8cd9f047a39020a4c3dd08ce0ea4243808900ba064c30d8485018a1bf440d871702a20ef406d80b9001205221dec0890326017406286fd10361c5c07080d50172051c9b88129044613340e08bd71b9d054637f88090f261bf440d87170df620643d586e3032603541ee84670172022402e83b9077e0d440038015085601cc0aa842f093206c42d18e02829304dc0c980e101aa02240188107044605640aa82ef1b5d02e600480b9077a052407280ef01e2039c0798e0b1c0e364c137832d011e38541a1847d02a1233e32e8655119e394a95ec0c5253204ba941c00700e9052605c8009029214fa92fc14703124bec70582d30661311e1378c469c4702542164151a432038a0a4c3bd0172197432a8483029239a49f781511ca6002c467c6390b7a167e5a7862716a5054600480e1077a02e4241934102930ef405c848308fa197432a81491cde05440058e370b7a168c5a68619169d054600480e1077a02e423e81491cde0cb41a18e6282930ef405c848108c61474044805d07ba05241318151119e002c7368d631c9e13ac2fa863918c2053c17580c50df61bfc40c88090f561e4c24d9381086a167c97748cf817211f40a8814904c60f74240848308c602240a3805d0cba19542de88cf0bea073c062814f0c65233e004805d1caa4be495e41cf8dfe20243c986fb10321eac1ee93810b4638ac29a8639039d05461de80b90902233c0a88e6d24d239820a8c1510292098c06780e1011217d471186338c663172711c59527021e44148881b044a1d0c10c4151919e02e424080e1077a00240a681511c4639b4198832d055e0b4c1998e519c264ef46ee4e2388c6022405c814904c601740a780c50dfe20243c986fb10321eac71148cf877a02e40a4848101c200244678e511cda0cb41a18e609ca302e432a84830cba16f41de80e1001217d462e85a31ca1233e1de80b90292098c240846301c20224004805d029e031437f88090f261ce492f81c70b464e041008e011cd905261de8149119e4e940058e40919f02e423e814907ba120c23181470cba19542de86f1233e053c62f85a3119e38aa8cfd3031cef09741338e2a8de301740368e3d1c52168c9414149877a05249d293bf1c81052605c8481090611f4231808900ba197432a85bd0de23a2c61a8149047a38a41338e7725224a2a0a4c1490312364a61ac6a90d4e025c21b845d186e189c61a46f1877a02e423180e1011200240a7814d233e1bc40a4823d1c820cb41a18e3e829302e424084631b3205246cb519f817212042318e471c6a052613381488de300ec21b809d0de2206c3d68e64877b02e400483bd01de) (ReplayFast.packedGroup 6 0xcc415793310f8502160948e770de2022402e80c50752195432e85bd07ba021442b8e391c5e120417781cf1d1502160948e77010a215e0448dac8de304a407080d5028e121c1ee86f1044600d41d4808900ba031437d88190f56215c730919f090939861ee842b085e387631c849a8de30ea432a865d0b7a1bc242bce2b1c3a070c5eb46b381c20354111821f038208948ea4433a4f2097c71543118012038419882af01aa4ab4715412981720024094806904da0c44231846b08ee11c4014810501c618ac48c435da5c23992014ce891d0200a429d4311825209b4004835d062204a413693a500d202e404481470012017435484331cc20cb41988333055e0b4c3598e7d04c6031437f88090e1e398c0828a8501c6023c48c81810bea215c709816b1b4939f60048e491c0a37440828143021a038c9c9808f02d63662359c08900ba14bc13180c50dfe20243878e6308f61aca731c05d1c2a4cfc6ef4e6188660c44094826d274a01a405c80091c7e398c35b8e609cc739bc0828a851cc6038a71fd3ef1c1238b635b8e5a9c1339bc23d8e688a5f392423d8e44886704a413693a5017200242978331055e38b471f8e090a7e10ca716c52f025200241368331055e0c449d280b90112017471f8e09086611f42408e491d02098c7164e3f8a5e04a4004826d06620b4c18893a50172022402e8ddf1ba22a141318ddd1c5b031421a841d0df93826044810d099a342431693148a5f0c44094826d274a02e4044800900ba382415980c50dfa206c3ce852f0d6e38fa704c31102524e94044805d1c120acc0628e2d1cde11f47384e2d8dfa206c3ce831102524e9405c80891c5a04ec23e8481086a3a02704c311025209b49d280b90112002402e82b3018a1bf440d879d0d6e14be7208e6f150a10d47364311825209b4004831106bb064c92f4311862204a4004826d06620b4c1579269274a14ba188c31102520024704835d1cc239c49708e689cc74aec7364e61a74a02e40048e5d8a7e396e73e8e4b23b60bbc6f18e8286bb022402e81291c124c6406286fd10361e749d280b90d6e358c7208e6923b60d747364e09862204a49d280b90112002402e8e090566031437e881b0f3a38fc7208e71086a14ec0148e6c9c7f1bf440d879d02524e94004853f027702e40448e4b027610d47414e09862204a413693a500d202e4044805d0566031437e881b0f3a1adc72084351cda0254a034311825209b49d2800906220c24198926924be0abc169852e8d67376c99f8e0e8a5f022402e8e3f04c6031437f88090e1e37549ce81431c1110d61ab93fc886714bc725435f9a561494684431186220d7c0c9816d090639a21afc31102524e9415980b90112017406286fd10361e7472d8d631c8239a48ed84831cda39c41aec5f526e23134210835d06be0bc417586b3086610d48cd4e5b82524e9418880b90d6e1dcc48ac2ef1bb11dce72584831c890c4609480090ee6064c0c883111bad1dce09493a5056602e4044805d018a245437e881b0f3a1dcc73884811cda0d5c9b8477382524e94159808900ba031438087f90ee61bfc40487930dfa206c3a18717122a033c1368069017238b41778159002a004c9d582150b2a0894a024e2da74a392c24086ff10121e4c37d88190f564e949e78e46922b0f7409480b90112002402e80c50dfe20243c986b7122a0c461888e5a922b375c2668d090c4e0efa188c06905924dfc018813c82db064c0ca8e7082530024094816d062209bc23b847508e24bb454292cf066b4b84741431188c6119c29f92fa82db04a41378009065a0d0c90c80b9062205b419a8e37020a2a140718e35012624642fa8e28866b04a405c831102da09bc004832d0686486419a8e5d1cc6476c0828e6101c6024c48c85f51c7d0cd60b68311025209bc004832d0686486405c865d0caa0ea42de85a31cc6245408280e2862305b4094826f00120cb41a183111cba11ec731416d80120c4419a818927ee05b219ac311025209bc004832d068638b41378009065a0d0c19a92e11cb90cd69818487001209bc19882af0d521a942ab929706690ade15b8e4aa6070024137832d0686382294bc08900ba099c05c85451a56189c158431182520024137832d06860c440c48e08862304a41378009065a0d0c7168009025209bc19882af0112017413385a305634a5c062416d832a0ac20a4c25f244504a605c814902524d7473a8310825304a40a48e6f001205b47138e7082db04a40a48e6f020a358c71780b90112002402e819502da186c06286fd10361c5c3a1879d1cea39a403591db1cda4aec071826b1c82071c2fa93fd189a085c210801506ba0d7c17882eb0d6618340aa850f23354aee0498e1f123139d67178daf8cba19541d48dae82db04a40a48e6f1c5e02e432e865508f636bc734414980120524231853f02d9399623180090a76153c73d416d88ee11d4238935f02d905260a4812927ae02e432e865508fa120c9f78e371b5f16f43aa4149a50604a40a480b91b5e476c73282ef273e3132732c06b00121adc7448e4b020a0ef26d7c0b90cba19542de816d0eab168c69986191a690526094861b029205b423d870d8d6e3a220a4c65d0caa0ea42de92830326022402e80c50dfe202439c80e101aa02e42d18c4b05de0c6c35b8e4b25760802094c46b0292))))) (q (q (q (ReplayFast.packedGroup 6 0xf740798463014637a42d18915123b4d0c2409368922b00a402e823d25a23642467c02926d1215e266940e8f87099471446b38122491c0b280250d66038a378c0ef01e63852364c4cd281e3712359c0fd030917ce92786e286bb00a40048df31c8204ee048813a86b300a40048df70276391215bc029001237ec723813ba55e059205cc197033637849a98dfe80f70174046928b270100a603d80ef01e2381c014807b01de4c0a014c13b001202e403d80f101ce03cc01482b71b3e48c49448e6c861b38bc32e86550b7a39a42d18d32856f02e448a813b80f603c40778e0700f6039c07793ca8053197432a8e571cde369c17786b7189a3a242fa86271d02312c8ed8481005216f2094c337184d02ce29f8e70810b0c64186407b80f60214004847708ea11c41ae86d680f704a405c83590166002c73b807b00ba01b432e865515962cdc31382130bea186459a92df23b616f203dc1290166002c73b8359010a02e404481470012017432e865502760adc2f98e29166e189c30c8b350b7a0ea499e807b25020314364921c856f02141ac80b3027604a40058e770112017423e86b3018a065415b46b3801202cc0708331055e0cb4199808506b204ec23d847d0252002c73b86ff101249dc69a844780ba1aca09dce4904e6002419882af065a0ccc02e8e4901264e0c91382231c6e08940e0825923a902ce1ac8085025202e4044805d0f86111c9d28d57018a1bf440d87170e861e7409d86f1122a39bc73491db1cda4aec2fa93fd0842005400b842f02aa085c0b382250456367c07f80b28de304ec04287c3011201741ac8129088e4e946ab80c50dfa206c3ce86fb10321bbc05c86f11cde10d47368095246211e49478d9e8de304ec05c89148277021422393a501720024720813b1c7e1bc209dc13b088e00249d2872f8a7e4d8a09dc447274a02147248e410f86022402e83590252355c06286fd10361e7423e86b70275111e04287c306b202e4044805d0c36031437d86fd0dfe206440d88090e9e1c5c3a1879d0e72233c39784471cde39a471791db1cda4ae49fe859506aa14e47334447817202141088e3f0c361f0c04482ef189a056400982150456111c98f80b900ba247495c472f919e02143e1808900ba186c06286fb10321b8c09480b900121cbc7378e691c1238bc720806b23b636f473680cd10ae14e473380411bb1215e06286fd10361e7432e86550b2a16d491483f510ad1cbe4678daf0e5e4a0a6d7c7c30112017430d80c50df620643a78359017236c46d7891d8c4e187c48e8c4c9bb301d41e983ce9b63233c05c933d08264a947164daf8126031437d88190e9e0ac491482af03820c6411082250501233e3e1808900ba186c06286ff10121ce41d488cf1b5e0bbc9858e2e9b5f195432e85bd017231343138c4a919f195432e83a90b7a186c3e183590172022402e88cf1c5e390404985a31a6648a40e08619044236b6112921c919f1f0c044805d0c3603144678e291a6a4f5c9414d3581c23892467c6550cba0ea42de80b90ea9215e253801724651f0e0c981891c1517ae21784a686b3021409480b90012395c1ac85eb1ca64a9c23d85f3251238f22f9c2731b7917ae0058daf1c550d6609480851cae17cc23e93d6810b11ac05c80850c722ce2042c08502520d6400588cf1cee0224004805d1c5617ac062819525c239622f5c00900ba1bfc40487390bd638f4049827304460cc40e092608bd7476c72a80b925110d6604280b900121f0c42b8359274a17ac378c6b71cb90d6642b800906b2186c3e180850172022402e8d351c5e17ac31c86f10126165490e9229044a4d5a69ac61b0112017406286fb10321d3c3e180b90c72313c48ec30f050d215e3e180850172215c9d2891d0bd739a4720863923b617aa48ed3a5010a02e448e84831c592476722863905de313a42bc7c30172215c241816d01721f0c42b91db0c36038406a808900ba247473686391a6e48742fa8225043e390248ec0b910ae120c07080d5123a088c10f81c1044a4a0c044805d018a1bfc40487390172487c0fd82af0631247604280b91c59215e32e86550b7a1bc23e1c129010a393c72987c327ae4b223e1c12909064b22042c1290172197432a83a9010a002c2de86f1062238ac2d186191a650216042800906b234d49d282b3017204a43e1808507ba022402e80c50df61bf440c881b0f561e7442b8e410c7210d448e849b1b6239b242bcd35274a0acc044805d018a1bf440d87170df620643d586e3017204a43e1808507ba00246d682ef10ad36b631c849f0d6e150429d8e4a9a6b04a404280b90752195432e85bd001214fc2f986f18c720c422f9d2c91c9d0d6629f816c810b04a405c8085274a002c3e18359032605b472084810c7217ae73685f51a6d0d6605c8129010a4e9400587c305660f74044805d018a1bec37e86ff1032206c40486e30f561c5c3c986f110ae0bbc17882eb1ac618e469b849f093617cc2f586270a0e4eac1df867b06b2466a42bc0b9011201740ac800300e91f0e9d38dd88de3390471e86391a6e1adc3138e4b2702120472341cf9cb213346e9408587ba0ea409480b90cba19542de8e77010a064c1888639039e393a188cd370c4e34d20e7c05d1c560c442d186d2810b04a473b80e10112002402e80c50de21bfc4048739010a) (ReplayFast.packedGroup 6 0x9049538df71c6603c49a98dbe84830d640368095001209040b28033085a18bc23c84810e1909060ab8413005201746f78de925ea11d407881cf1c460d8c6fa83d9277e1b4c00781fc839f1204467406d8052028c12093a50a5e4d4c6d78241274a14bc048800902ca041c019803106b236f49a98029014609a40e7805d00da39e46ee8dc31c8e00f40a0808b063218ac062431980d2017437d86ff10322024371870f00e604b41e982af063101b612093a50a5e02440048165020e00cc01883591b7a4d4c13481cf00ba0234314802901464e946d3806900ba01b437d86ff10322024371870f0bea39146da932d007a0504157807307a60c6610380e1079109060e78029001224549a98241032e02e49708dda84830d640e7861b122a36f49a98dd90c360d640e7891526a6198432a82dd0e2211c49ac808d012200240b281071b7a4d4c02e80c50df61bfc40c88090dc61c3c378824127c6373c6d9814100e10906046805d018a1bfc40487390df620643a786ef044a00a40518283243e185c18c922903fe105c00281c3056a027c6e682411b1d1bc602e8dd31b6e34d471541cf86b200a405181cf274a14bc9a98dbd1b5e14bc004935304d20ea4967805d10ae1bc47238ddd1b86022c01e8141018a1bec40c86e300e60f747068b350a751bc6004853f04d2017404680c50df62064371802901464d4c23e85f50de1215e297809100120594083935307524b3c01480a300ba241c04680c50dfe20243878da70bea01746da88571c95241e02e8e471bba370c741808b0282133495e42b79caa17d471e41cf86b2186c62f93531b8a0d6430d8c5f012200240b2810700624d4c6de82b70a7e186c1ac8c5f01224d4c6de800902ca00c408382b707524b3c02e8907018a1bfc404870f1b560d6430d8c5f26a6241c048800902ca041c6de83a9259e355c0e79359044a3652483c655075219742de808d1bba3a0c97c84cd120d36561d486550cba16f402e921f243a168c96b830b0561073e72a93bb1ba6073c04693149aaf317c04893531b7a00240b28031020e0adc1d492cf00ba355c9e3808b038e4be491442b781c2088c15b4c5f8752195432e85bd259e00a42978dfb1bd2168c6ca831d18bd365604680291bde03c46ca93689b7f376c6e38dbe9bb338d46ee8dc31b8f0ad40a0923a9b8b065c0c68dca9b7b03bc0788e069aaf0d5c236808d02ae02440048165020e4d4c02e80c50df61bf437f88191036202437186c70e1e1ce45428d571b57373c6d99311281d355e048800902ca041c9a9805d038e006401e8dab056a488a542d3531b6a37445428e2897af4fac6ab8e3c8de31bc402e8db51ba2392401e940c950b05045d143598052028c004805d06b237cc0b0809102ca4d440198dbb02822a1404582630bea39b48ed842d1cd2118c23c84810de239bc73883dd0332486a542c35906ba09ac7204711812200240b2810726a600a4051805d011a11c42fa8e291b6a37440a082b5025a1c443fc8701018a03bc7024915805200246fb92e126d10d661ac80090a7e0d640148009122a0254216803306564da248ac3590052028c00488cf0d6609ac9cf93c68d671aa4359452f80524ffa1acc029014600240708359166a02e448a93a504d22a1429785f51b7a39e423d8e80950b038406d93a517ae4d4c06a800902ca00c4083924702ce2cd4231937f055e371454286f11d12377c72484cd01164c526e2c0cf01c200a40518293066636c42fa8e509b6337449de8e0497af00a405180091bfa2a149a1491580520d6459a80b901c2035405180090c3624545eb935302ca00c408382230a5e17d46d88dbda3b62a1473d4db1856e1bc423d8e7897af37f423d8df6966b038406a80290146002423e84811bfa3a040b285f50062088c724491586b203840048915150a1c3248ac0290172186c07080d50146002448a935302ca00c40838223056e03bc9f293c6922b118c07080d50052028c6f48dfb2686023411e82231b2207040738bd686b324541ac8b35274a00a405193d3278d1b5e35b86d6966b00a448a83590172186c59a435981c2035401480a300124b8424083590bea39e259ac0f308c6038406a800900ba2cd49a981650062041c11182b70826476c99e8e331bb636fc04582b502824a4a15bc4630052028c02e82b70116031437f88090e1e17d471a8ddd1a6a370a15bc46301c2035402e806d056e38a46e8808d056a031494c932c966b03cc23180e101aa00a4051805d1bee476c9a18dfb274608f410f808d1bce364411280c5007e10dc96d809e922b038406d80d50052028c004891526a60594018822304d218bc1048595166a12046d783dd01e6118c07080d500ba01ec15b8ddd1b86022c01e814124352cd648a862f01b603540048165006203841048595044609a41ee80f308c600a402e80b926c6022c06286fb0dfe206440486e30f260eec003934d00e518be07080d5001205940188223020e4d4c01480a3166a12043178daf832e37746d3c5f51ba118be1348029014618bc48e85a3263d34d615a932a8c5f03cc23180e101aa017403d8e35056e37743178dc2966b4d4c07080d5001205940188223020e03cc35b8029017209a402e8e4b1c7237846e3862f8116071c15a81410c5d24762d18e28922b00a40518915274a247248ac02904d2)) (q (ReplayFast.packedGroup 6 0xbbc0148e351bba4be415a8bc2805302cc9ff86610caa002c16e8029250a059429f847d085916865058315143d128e15a8ddb1b4e128a216c2ef1bc60bbc96792bf27e6168471b842d1c05168695f81c7056a376c6e58ddf1b4e168c07b8bd08a5f00246bb93f51add10ce027807c86b3357c32e86551c8a16f448e8bc3180230540e7c2ed05d213bc27586b50be217a48cd40c1824e3752005c0b327fe002c1ac92e10752073c0808029086639b47058d670bea111c1fb92d5018229b40b58d9e888f39c470586a90d4a155c73785451a5510ce97083a927fe4a1436b82ef25c20ea423885f511a2313427681cd1c2e206c37e80c501d203dc6d492ed07ee03021acc6550cba16f40e7810100ce0d647368e2f1cd239d42d185f506bb31740a68a8325a601e21acc6550cba16f41778e8b0a7e059617785f50d6e16820b0c5f50c65002e05981cf08c6033c0338029250a197432a82b90a3a4b8423e92bf0b7a05847368d651c6a39e40b282ef0b46031462586fd0dfe206c4048d5d0f26002c1dd41618caa197494280b3039e0ae497085bd257e11f428e8463019e00a41ac8e2f1cd205841ab85a3018a17d437f830d18ba20240a6879315060eec1e992d486b30bbc1ae83591bc50d762ce92ec86b30bbc32a865d0b7a4afc23185f5039a317440d86fd018a03dc70185a31c1d0ae615c83a908f60d6435286a90aae118c014835d1ce238e470b8e891cb60184216c0f707934ec40e6435d89da38fc35b8e0b0a8a17d469542b985720d669438e6c85730ae473882ef0bea168215cc4ed0d6e17d418642b3881a1784906807c839f002432e86551aee35fc6c182ef0bea31348d592e10b7a128c6c041659d0203dc70941619cde03dc70540c38c6a305a059d28501661cba060c04f0202019c03e40b39c0a391c2388e2900c200a405980c501ee392423e9362816711c47148061001235e408086ff10121e4c9598e4b0ee611f41ab891d1c920eec1e983d51c86020e029808280db013c98d40298052098412f8e2e80531f0c720400b87a60202004c06d0016002413a833105864dba005c06d0012058404a800b02ca00cc21680e109020cb41988333055e073a005c161012a02cc00580b7018201b401480091bd237bc0618ded04e60cb4198822306660abc01a84470859030e05980291bd205848ed8df70826002c06180b7018201b4051805d0cba19542de92f505722a7c95c92570da648c41ee8dfc82c301b400481610122059401892ab02c24d4c15943198ff21c2a159c00b0052028c94885f52601073e048800902ca041c923816726a6002c0e793bd0332385a0e7cdcb031e37820b0c0b3001602dc060806d0052002402e8de91bde14bc049922704e6088c112832d06620704932400b80da058418c82b3001601b40b083190566002413a833105a60abc1968333274a02541ac924702ca073c0b3810707910d66004816100da0c641ac82b2863301b400480ef01e6311c6de42b382c2025400480b306320594019842d01c2118c73b82b28633058405991db00da00a402e865d0caa37a46fb8def04b216f423a85a3191e220499d416180da00a4051800902c24e9413a832d06620ccc15782d306ba4f3418c8091248e05940b381070bea36c21aec06d02c2002413a833105a64e941ae852f012200240b28107248e059c0368331055e0cb419983c984c636c21aec06d02c2002413a833105860cb4352835d069e073e048800902ca041c018924702ce01b413a833105a60abc1968333274a01a402e86b3269a36c406784630116492406281cf1b950d76036816100120d6613a8331058600a46f8416180da198432a816106324d4c6de939926b60d0c16d431981de00a46f2416180da0024330865502c20954196833106660abc18c809126a6491c0b282db02ce00c40838343044610cc6d8431980da002412a832d005237a412c93671bdd05860b080290c56028a0b0c16100da0acc13983190116023472343198052028c059806d02c20acc13982b700ba031437d88190dc62a142fa93371c690ace048800902ca041c018924702ce4d4c036805d065a0cc41118333055e4d346d8808b018a1bec37f881910121c9c38781b9025a372a0b0c0b3005237bc6fd8de908e200a46fd808d00da4cec29740b380da00a400486610caa09bc1968331068636e416d406d8052002402e835900da37cc727816101224d4c0b28dbd006200cc08380b31cda476c216842b1cd203842318479090210bc1ae8223056639c404581990c520312059c02900da028c0598e2f274a387a120c05d018a073e02e86ff10121c3c9f4812c816700a403681610166062c70540b386b201b4727802902c200246dd81411b7a2e8c37188190df60964046805d018a118c23780b280db0d64014800900da090403493a517ae0c648ed8095082600a400481cf1bee0594019842d09021b5a0e7c095001201741e481cf02ca36f40198107085a10ac2318479090210bc9648629018a022c6e8938f1c9518a602e86fb0dfe206440487ab0e1e18a46ef86c91d1118a61ee8e1c839f00a4004805d1bde372494280f108ea031437f88090f26073c711835106c637d41ec83b9099a14fc6ff43c980124d4c0e78e23006604da120c06d005200241208319a4a202e2120c35902ae01b48ed84130052) (q (ReplayFast.packedGroup 6 0x367400981cd02b108567028e49066e06a631c8c908187002c352834d05721aa4353824f03020bb415981290d4a002c1a68157018611f429d85410429030e00586a5069a0ae4354818105da0bbc353824f035204a429f806105de055c0c9808908c6120c0e6881b0dfa030c1acc59d1cf50bb6353824f02ae357c7148e051b32018419b816b02da28c44fd8a1f146e13f4277860105fe0bb435a8414861b00246bc8d730bea0bbc6ad42b982ae0adc7158e3d274e4aa44688c4d185a1adc18a81cd1cb2206c39b92e12662394a159ce031c36365a11ec00902a235ea10ac0610326022435486a7049e06040b682ef038e08f40d482b31b2608ac0758b73042a106436742b385660bbc0d486a90d4e0cdc91e8c2d25fa105c0288c210802117a159c0091ae6386c6b5423d85de018404480091af6381c6cd8065020603a40b589f914522894117841708324b74021926a82db064c0448e3d1b3238140b580eb066e06f451b8a310e5a10649ba41658e020312094c6a500160d3409481510d521a9c127818102ca0bbc0b681a909da385c70d8da88353309c5b683370456364a0b6ce071b3639640b584ed1449059671e8d991c0a392c0b5833709da28c2094c0091af235ec6b991ab05de04a20b0c465261d054602780652635030e23280c501f203dc70340278d4a1aa42ab8e3d1c0a392c724833709da151463e400b8016034406e8187004e37cc6fd8de9011a018413293ff274608f410f822308e2379c6c88225003e0114061802901d23792061c0091ae210e421b8df5080237f2013c00b004e030a06bce6f1cda1aa43538d9f08ba060421b816b14a1030e0048d7f0196035c330937b00f102ce02891de812f013c8ef4027804e002c06e80d10012198432e8655012e360c71a816505ba377415a80b31c8e088c01a870d0b6a3a1c8d4859901863a02059c2ef178a18645e340978c36009c00580dd01a21aa4330865d0caa059416e8097274608f41118181006a02cc0d48089001235dc6b78d731aea35ac03082b508e201140b580e914324b7420b8a128167002c06e80d1012e088c01a821f044a08f49d18655004e02240c380df01ae1974059870d0b6a0fec1e540978016198432a816505ba009c06580d702da025c1fb84330cc2195416e86a90302054417785f5267228a20a8cd5f1c5236646e88e05056a05ac5098a0b039e286204bc16d0196035c32e8655012e013c38585b502a20bbc0b041a98e1a16d48d4416580160694013842d01be032c06b865d0caa01e4040802107fa16d41e841518196035c004922d1af1025e35486a708ba06040b282ef012e06a415a8e371c0605446cb41a99b96377c0a88d8e82cb39247028e291b32374421b816b056a28420a8c16b086e288a04bcbc51782105c5dd40278112002c0c392bf259e186c0138e6d1c5e39a49b283570b46025c6eb810d02ca17d472081512746388402280190d8e206c37e8791018a4ad407493d082cb19547178e690b4619742de86a9061a31740a6817f1505025e7178e690b46195432e85bd0d52048c9998e0b09da0c342fa8e4102a208f40b5818114d5009e32a800b0cba16f43308165012e002c30d86550cba16f496792bf0112061c06580dd01ae03443548661004e0b740d48211274608f410f8223030208940e082b306b238cc6e78e03084638641ab810d02d6011407480190572026a1acc2b51bb6372c6c785a301d248a2159c00907920d647198d770b2e0acc71d435987920d641598e7e87932f0c600814d142d0d660048d811ad635cc2d1816b142d06a632a865d0b7a05b40d482b306b238cc7148e3b05de17d43c740978caa002c32e85bd0cc2025c0b2ce3525f2059416e8ddd056a4f9c60a4165834a4a1a04bc00b0c36195432e85bd259e4afc04481870cc2009c16e8165012e08f40d48359084638dc70182ef0bea03dc1e48c4c86b30ad425182ef1ba106a61ae835882db00246bc82ef0a5d059632a865d0b7a1aa4353845d0302059471b8d971c0610dc61a816b063628420b2c6a70d52117435986330c5d009e00580dd01a20694216816503524d8a005c00b00121b246b8400b801600243648d7e80170224005809304d6088c013821f044a08f49d1819302da1b5c36486f08e1b0404013801f0e170ff403e46f1801202cc6c146d7820a11ec07146c98016024c13581a98352088a059c00908e235dc03080b28d670ad46ef8d8f063630d2317c62f180118ce2d18e7b1b4210dc3138be88c5f305420b8be682db002c049826b0446009c9d1823d043e089404481930c5e04040b642e985da0ba435a919a8c5f4b3c95f80091b0602cc2168629820a111e23e80e2835304040d4442d80120cd635b8d868573491437941a9804e05b600f8078816700246bb8d851aea35ac1328045086e03b4014d3b3013d002e32e865500164ffc0c9816d1cda38bc72092e10bea16f4734830d0b46053c62e400ba50a002400593ff016600a40d48d7f1cda04042fa82b90a7e00246bf83a900d6359c22383f700fa013c969933914d906a60d486b7066906a617786610caa0b7415c8de306ba14fc0d442b989060ae20d4c4ed03520ad471c435d85de4fca014c0b327fe1954004865d0b7a00a46bf8e6d1c5e39a403281010b4617d41ae830c8053195432e85bd01664ffc330800b05ba) (ReplayFast.packedGroup 6 0x71c12c90a1056605a47f5407780c201dc1e886e30b2a2064961407780e201dc02083d327da4532159c143021a0644044806102aa1c6438b880910361b9c38787390dfa1ca40388077281207f406281bb00820eb42ca848b056509de0448276842b085486f90db1da641a480e808b05de064c086831102a60ae48414311832603c438b881b0e52420c0a1833703720ae60b48fd4842b01841328215056a40348138eb5204202240c980f105de071c10d874310361bf43a880c5202a188c9ee4215842a3af4838900d032e484c830421584ca018404482b903260854879430d82d6420a176c351076a1654231912705d301ac1e842b985de071c15bc21b0e8a202439c9222842b408410a8ed4856745348aa853922b909de0ac823d839a086a10ad213210d07369c8871a83931f3c3ba416f84ca01840c9927b24461ce44048770825314945cd4085810a4dba06bc0c3010b002c1378343065a032c149402790321c52005c00b00120724005800902de009c09493a517ae1a941a6800b01ae02349a980091af64c146b78d7300be065c19b8d6d021204fc0e681a11b0e11bc06286fb0dfe206440487270e1e06fc096812f055e147c04241cd80124d4c6b7805f011a491c0b381b90e5a1fe438080c508c611bc29f8d868253002c00481290393035c6bf416f81ae360a094c00b26a6198432a82dd0d4a009c1a6816f01af04a403286a900f24c6c06580d682df4d4c0048d771af635bc6b982b5066e2aa20b0c109027e04b2061c0091af9009e00580270012030c6bf412981221aa49bc40d7830a491a013c00b004e030e080806501221aa403c922d003a4dda013c147014602440048d830bea35e4135822300620cac0d083348017002c9d2802727fd01b61fd85b2804f002c9d2806900121a9c06180271afe39b47278e410bea01b408180d700fa014402792d3049a4bf499c8a0481af393c0048d7f0cba195420683f71ce616cc7348637260d01b60138e6d00164e9472085f51c1600246bf806900da035a013c6a501860d3400593a5004e39547098e47066e04a2013c00b01861a941a6816f004e0584177821500d207220b6c1d103e9058608186a5069a4e945eb80691c7a381419b816107ee10cc7028d5f0d5206040e68d9882c34e9408180691c8a058402791bc82c3018c35b8e4b0d5206049b9816c804f002c06186a5069a05bc9d2816105de0854013806900f2073e06580cf0a7d058671e8d5f1c0a392419b86391926320c0e78c2e804f009c35b82ef1cb2385c19b8160842b1aa4353804f25a6014c99c845f144a28a420b8a228393040c03c416fa74a00241868d7a818705bc0058009018635fa0b7c16f0012360c061800a82df002c0618009274a46746bc4157820248b20a5c6cf0435030e059810104da4e9403486a7052248b4128400b818637a40308dfb011a002c6f981571bde028c6f2818d066e03d49ff809308e2031437d88190e9e487c9ee82250c2e052c11040c38186002c73680890d4a0d34705818926ba05bc0e48e4f1c1603d4717806104b2031437e881b0e8600246bf8065042a040c20682b300fa390400d823c8393393c07a81891c5e09640308d630112197432a85b51ce609dc31b859925fe13bc2758c9124520ac42f885e90672072433e919a856709640048d7f00ca071c2fa8217044e08ac7108d9f00a24c6a10ace4f1c1603d4717806104b239bc31c821501260acc6d6821e856703749664215a51a39020b7ce6d001235fc73884ed257608540b7823d04ef393c32e86550b6a39cc31b8310847b040c03286a7081a49cc03e801f009e094c110416f801235fc7368e7109da085408184872576382c0c480891c9e03d4717806104b24d7406286fd10361e743a1871700ca390413b843502de382407142159ce2382c72786a90d4a39bc2ab85450c7234b20d4c06500a201f209ac0c50c721bec40c874f050d030e00581570326022433086550d4a0d3406180d101ba04d471a8e551c26018419b80f50d6e3a0c0d282dd1bba4dac15a8bb705de18ac30c8e4724860a1209ac0c301ba0344352800b069a198432a81a9034a0b7409a821f047a380c6ac8dcb056a085211ec2250cc2195416e808502ae064c044823d066e03d49b58419056e373c02f82b2856f4dac03082b38c320a1211ec6610caa0b747158d612776085642d808509d613bc159936a826b198432a82dd0d4a0d340ab8215026a380c7028dcb056a0d7209ac08509d613bc19b80f526d610646d385f50be217a46af8e29056a04d45db867b27f5085615b93a7276d06a60058215259105862fa8c2c8187002c0ab81930112030c71a8e551c260cdc07a81610d6e3a0c29f84630479058672a8e13066e1a941a68e4702530bbc6168619185d030e352800b069a030c0b08215025206a400481511ae50ace2f885e905d22eda0d4c157066e0acc29f865d0caa11f42418e370b7a06a2159c0f5066e064c04484710a7e08f6030809301c2087c112921e842b002c10a815108590856352834d0d52060410a86b71c2d085619b86b71ad236a40e6c16b1462287c0e78a3682c31adc72c823d02534b3404986a724aa087a061c6a500160d340ab81930112197432a8277057204a418680650186023c07d80e308c611f424192bf0b7a0854177835902c21bf440d87170e86)))) (q (q (ReplayFast.packedGroup 6 0x4c602f8130825b017c0964421811a108204ec0870139028604380a0898b19bc262421b8116086a261c66f0985086604582188aff19b42bf45798cda15e22bdc66d0af51cd640887bc8e6720443af473190221f7a359c8210d651cbe410874a8033202400c472d90121f92394c8090e651c2640487088e4b206498b462190321882391c7850f051c763c2876c8e371e1439247198fb21f5a38bc7d90f911c563ec87be8e231f643dc470f8fb21ea2386c7d90f351c2e3ec87228e0f200c3f8470390061e9a380c8030fc118be416862e8dff20b43f546fd8eee1ff237dc7770fd11bc63bb87b08dcf1ddc3c646d18f9e1fea367c7cf0fcd1b2e3fc87cc8d931fe439646c790361e1a361c81b0e611a8e41486a28d6b209c35146b3903e1a8a352c81d0d45194e41286a28c67208c351462f900a194a00cc6cb00311886361801888bb03bc02e845c8c370bbc0c98261064517c602e818901e2051401e816908b9052603081488bd3043402f925c8b3b01a49bf421d812608722b2c09323c114be03591a6816b023c05a40b1811e02c2103c069040d109e04a842688570254215420f80d2083a105c069041508260348208841b01a410642238126088a10fc093043d08860498220879701ac1e5413d80ce04f2040c065010102be04780ae815b023c056413780ce04da03ec06500f9057e048815e82bb02440ae41638122058a1e6c06b07990f3e03583ce810b104c04240b9832602e2277c009256113ae1b491c0897301448d944a3820649ca245c0091b0910ce0048d7a885b00246bc4423801235ca20ac0091add0eae0048d6c856f00246b54139801235c2062c0091afd01fe0048d8880ef01dc09c90e7223241dc880806104b202240e390a1031203d415b8f7f045605ac10b87430e92206c3e786fd0dee031404d80390076011c03f8ef0856f44648509077220239ac15b8ef106730acc7f5430d8e5606e215cd1d3042d0ace07a8189038e022412c8061021605140b48415007a2e8c19c86e30dca1b9c40c881b10121b0c38a87350e821c1c3958019085a055495c9223042e047c0dd856509720bc4340822d0a0a466a09cc07705720eac219825b027241a47a4906d20c2021c11581c7061904e60c982b30272108c76a445da74201c209cc25b00ce071c1ac81388567022412d90db1da6420c7b282ef01e205ac01d822b05650f46078803d02160f421d5c3ab086741c486f90f30112064c1778265038e086c3a487cf0e3a42347ee842d8112042c0b4815287570ae41d5906d21b63b540c98423a10e0cdc20a8fd88833019c09c441581e205140b493a11745100607883d1a6922e8a1dac8030e990eae15c8077076a0eac1e4cebd20c23edc19b818d01e2071c030808b04b6023c0a28ba30dc61b9c40c88090df61d043958753018a085c0df81b927ba0894113848d02ce4194975907c8757019c1e4825b0116071c177821b0e86206c37e874510121ce437386cb03260184085823d02d23b24078803d018a4ae400c807508c616541a883ab07a60f2c85943c984b6022c0e382ef04361d0c40d87510dfa1d144048739032601847528fc901e2031495c862127b90ed612d8ed320d2420c078819305de0cdc7ea8235828a05a411a81b8876703c45d143358d7e464a15cc077057241c486f90f304ca071c15b8f75211a05ac11e810b1fb90ae603b825b05720cd48368089210e03d419b82b71ed605ac1d6c3ad007201448628233241d0eb60308f6b210e41b407a807886bb05f449b424d8c26093219ac25b0116071c15b83351e924184115830d842e1d0c40d875106190d66083823d06230c440b581691e4d0cd612d808b038e0bbc10d874310361d443a288090e7201840fe833504563d6407a861f27b90cd612d808b05de086c3a1881b0ea20c347ac80eb0622022c177821b0e921f3c37b823d0006026a186c25b06190c467ac81711f910c3607a8337050108f6045819305de08f40a942b984b6436c834808b03260bbc84180f5056e3d94115816b04321d243e786f70e3a0ae211ac08b0e5a1ca43fc881b0e8e1c5c11a42b7809e019c98d42b3a71a086203bc0770566439c88c9077220240e40308259011206440e390a101ea05447bf822b02d6085c3a1874910361f3c37e86f7018a026c01c804700ff4534032807f08020fc48ae846722a90ace159907121be43cc813808903260bbc0868265038e0ad410d87450e861d24404881b0f9e1c3c3b7871d042a49ec0a981af21190ace12d81510566018415b906d20423dac0448193021a0ad4075830d218a014484380798112019403c807f020610141fd910d220a442421d804708ce4b72186c0eb00c201940e18233008a07ec39e87350f9e206438186d10dee1c4c3a780c50032027c099828306a20ecc2449109234e443215bc25b0116071c15b900d1e6a064c17780eb0456086c3a487cf0dee1c7480a816b0573026c0018152856f0ad40e3808b00c2096c15b8f4904564b9a15bc2b5038e022c030825b05de0ada159c25b21b641a480e8f650116064c177810d045608643a487cf0e3a0c340a942158326018415a939c80ef0854873911920ee4404778903900ee050c850407785663fac08680f1038e022412c8061007a2e8c37188190d861cd4979801903fa118c1a883b522aa01ac03b42b381e2) (ReplayFast.packedGroup 6 0xfec7c487cf1f0d1b160e3825908a21b149938f348d8b09640e38451027e3c9a310c1c701ea0964113878d042e0ccc3a291bb265e033406587e50291151e08191b689673a540218ea488a303d40b5844e86bb0c441ae444f84561e4a176d06102e6421a0bbc69705cd00f603b815102ee437c83890f31dba42341d9803d05da44aa1d7c47b239d0bb61d980ef0312022412f81c700c20c241d780710dc61b94013925b0d8a1c9491a814925c6086c14c868105da0aec3ae8fdd0ec6042c0b4811f0c420554259847709fe13c2176c089021a0bb21d7c0ff04be071c03080390082448422780b1044a085c39c874525ca165499093af0a724f7c1d7912685db097c0e3806100e21b8c92d87250c420bb497143b3828a3f7201ecfdd007a062404483b288030a9433443d18d2e179a1d9c0f304be018403886e308d61c920bbc15102ee436c76a8fd920da042c01e908702d20514200422d819a032c19641b984921ac20bbc17701fe11740a8807706121fe40dc8786837b4c3435241b982ee1fe422e807703721fec07f83d100aa08b40de873908121a5c2ca85e4845b0f4402a80ff0ffa1ea40dec225015a02c4228817e82ef200c22e815100ee1fe44048df91d7a41f47db80e5019603340e38257061205141d986e30dd2496c36287e90d9207ec971821704360ccc3408229045a0a6417a8767261a1ccc35282bb0a8e05dc0c581bc9013200c3fc8077101206e2408c035074120260658967028a050c9928fa0900b07540fa480388ba054403b83090ff2200c3c3cebd1f6e071c12b8145007a0ecc3c386e30dca419492d86c5246a01540fd92e3042e086c340822504520a6405682f502ce1d9c08e873302120aea401c7f908ba01dc0dc8803003a015491583d1028a050c7d048038ff6062407a81c700c2095c0458803126e201410b82250f1d2016030874525ca4c849d783b30bd1200e0c4808b02ce05a405685e9044a49ba1e8c78707a205a47e847fd9d0a0acc80047fb828a050c9938fa08ff305cc83047f184b2166431b91d703f9117622e90688fd7133409947d98e4a492a3dfc725249906e60b9845d037201da39ec12f277205522f4c46b1ff906e60dc80cb01f63a942f4813f264a3ad22f4c0cb019a0cc415782c50bd23ad20dcc1c704ae06e439e81c704ae1d1499781fb055e0544752813f0fc23ad20dcc1c704ae06e439ec217044e08940a88ed100aa1e3c05641b981ea06240e382570e8a1d1c99786c903f60abc0a88ea502d2498c0dc42b986c20ba20b9c45d038e095c045807706121efc07887d91c223d64115803b042e0ae43de92530dee1cf404d86050a1e05cc1e447e9838e496c3f3c1fb0fcb0abc19347a981e2071c12b8739042e1ef43a285c90f511f6603b87bf0fb23f240a09015264e425a3f0c1a326251f7e1a990b2839b1654174415382a6073410d47d98f7e1e1c83f805508ba071c12b80771f92042c1d9803d0dc61b9492d86c5246a07ec10b82af044a04740b3921701591f0e99080748f0f03c412b82270f0d0f463e1822707a23f423e1c0f1038e095c3c382171fa21d1499083b28f7f11740e382570f7e3d6411580eb0f851f5e02891ba8f9f166c23387768f9b166c3e4c35307751f0e10b92530dee3d641888fc90086026a3dfc1511d911ef612b8e4d042d1ee61fb81a88f63180c359478f8162146c0bf45e9829248fc2f4445da10601dc3c78ed308ba438a3d4d32127bd117622e8fd48f4f03fc22780b08f3b494c10b4787838a00fc10b93c300e1117607a818902d2051401e807108ba1b8c199926d0f0e0ca23c7d08302a23d940b5878e8f3701140e2879381364e2c10b478f82fa27ca3c6c08b044e071415c4787855e0b1480e81410bd10f26351872306790d9e1b383650cd10ce603892390bd108d69a4807080ef01dc11a833920e243cc88c81c704c20bbc157878c875b05c43c24339867208d43c39101210e0cdc83683ad07923b521d6cf6b210e0cdc836816b01d6022412c83ac8f0f08d40e38259067201dc15787871e9208ac10b8745265e05223c3c1c704b21e1c10d821705de08ac7bf4339846a01dc1578339223241c4879826105de071c3c6c21b0f0f1d1499781fa8be3050c2f4433982a20ce483691011daa421c19b83c98be23f6219cc23502a201dc1e48ef11cd641dc19c90a08793071c12c82af02921cdc972821b05de0f223c2c10b04791e0e96083ba846b01dc157906921ce436c86f82ef04c208d47b2822b04321d1c9e4861b066e420a11ad06921ce436c13082ef21be054476980f121060cdc11a8fd4848301a41204235831208d215cc257057100a604380288eef018491442b180c20ac23bac0e925b91dce03591c880f711b403d46d380c61b4a3b8c18b24fd08f6130823c8edf11a49ea476d8a3a4e3a3afc25b27b910d604684348ea3018c998474d88de4ad23a5c10b275905860c581608daf01ac36b4749831650223a1c18b24251d0623393aa8e7b021c9ec473984be4ba203ac05d00e901c602e807080e70174039457d8cda15f20a9c08902a507ee03081fa813f021c04f42178116085a0aac08902a9056604481588777018c1dd409b810e026a20fc08d083d0ee603183b88783018c1e043bf80c60efa100c061040107f603081fc83ff01840ff413380be04ca097c05f025d)) (q (ReplayFast.packedGroup 6 0xe9e23f83a6919f067c1398326852b091c07ec0fd01610a3e14a80cd051d215e18d9187231e1ae2419c51b01560612416c26f066120a62ad857a904f12bc2624823895e208a412c52526c2152c38c883290474d8426287b71061208635e86b0903f144429e481d8caa1ac23fcc2fd0ff10e9e1b483ca873b0e7401083a6903703fc05848198cca1642404c7110d69200e35d86b08ffb13f42a545e98bfa17a23fdc7b50fba15e432684c289f314ac27c47f9861e0bda3f7c1f105551fa632987070bed1f9e1ca85908ecf1edc3b347e58d7e0d2a3efc56b006d13d629184f48f9f20548fc47bd8f6e13123c9c67323f11e36139832c8f0f20348fc4785892610fe302843e8eeb15ac2b480368def142437b443d89fe10f23a3d387067908de13d82368bd3023404585e88e531a6c3f746f78112021c18281b302f11bbe9cd87c50c371a6c8fc45e98aba17da29ec6bf0d61113e14c831b05f510f625884f6875b01843cb92c5245e4b2c00781fc864702342388724814b146c052878501c50c461b083ed239d0bae1ab83df05830eec2f9807484ef017c266874d239a04ca0b0c04300be03a413b816124da1bba13bc1750135096e12d8337064508f602080f107ca01d20e4c25b066e1a440e4832282af14540c2414b80820f641dd80e78be601ca050c61308bd027e31a85970c61025e0808053236101be0cb82b5025901262c38403074100f60fa829d055100ee07680470876027a00cc227038a1ef2004c03b12ce002486d80191daa0bac8434019a0da421c87d80b3218a0404032808900c2055c7ec91bb01023dac09f8049003a014c810922b276a441420583fb220209dc886826508761dd2004c9670076113c05080e5007a03bc079806f01ce42e47ac909704be071c030906100121f3c7e48019087a428200cc10b01160bbc11e821b02ce1d1496c8729003241fc0f28225015a007402b82c10fbe42aa01ec0a1007600f475e906100ca03a40ab8f48807b028422789670076025c0e383ad007a102c072807d009e1e3201ec06501ca055c188803d0f0d025e050803b0f26052c04b80f71e0d14b6205808082973b2404b87928143259c050814b0a5a4182160c3f308320b041d7452d828a3eda0a5c0a1089e259c0a5803a88a3068c09b435d834e14f21acc10505210ace01f807484ef09dc234847322d909de8bc846722dd052e12f81c700c21f3c296827706b210f40e3806102960374244414b86ba186c0a5846305660514366847721750ace1ae861b0296118c3e786cd0dee0fcc159435980c2071c29687cf087a0d7430d814b0bd2051423590b884ef14b43e7834306ba186c177814b06b2069413b84508a5b3f8c0a2909684ef042c0a282770a5a42ea30dcfeb028a42821acc33300ce0bbc0a5821b08c61d1c9e4861b055e04f4015801d020e0d6411e80fd02ce038c14480ac8f9f1f3c80a81451f411f3e0a081431f9115c62b886688f0b023c0c146f79fd63ffc7fc819308e6052a228cfeb1ffe064c23b814a8143113c0e389670076028475e83ad9d923a9437b813f08a21e12050c44f04be00ec05080b304be071c3f280b3020201940ab8311075a00f43e740a1816641847db9065012e3d240ba80a08fcb05441888f7b0142433a3e7cf7f014243521d6c23d075a042c0508f26889f259c2278ed3210605147ea42c185820b341b6c36d06d619a23d0c08b04c21e820a5c08b04c20bbc0a5444f8076259c05990c3038a04048348fd50216420c09f816921c6407411e844f21cd1ea691b81fc8f3709bc1a184888f271e4c07480f71f111e4e7ac80ed21711e367bd80e9212d0d161a286b08f0f1e1c085823d1efe03a485047879f9203a479347859de21e1475246f79d4a05a476446c5896213c2310c1c3275248dc0fd44b385360a9a244c10505250fbe1f783ca88bb0c6c10d43ad9ebe0eb47e844519d6a10f4772444fa45600748dd443d834609bc1a182c5064d0ece12f81c701160184965932f0fcd0d760c9818921410bb628b86b0807b0d0c1378292807700f401d9112856704dc01991ce807700f401d90fa846b0d9c1d1417384b2166431b863080ef1c24379403b807a41cc22e81c704b201dc115821724a603ac0458061007a05cc0c4816b08a21a4401d8039008e3b9489c920b2282119c89f83f1100101de01e9073007a3dec0b9845d007a054403b8ee482ab4c8c0dd407986c2120c8e740779cbe0acc7f1403d807a01dc83890f31eea42340aa8edd1fba0ecc03c41559eea437c12f9071211a05ac07480a12192014404480611fba010c8dd8801020610141fd912b2242449c21d84670ee90286117879a807700ec073879280f305c4085803b01ce08d203bc03d00ee1174176807904b241b47a481c71f6e03d40ba8043089d01e603c80a11ed60554175c1451fb1055601d816b01ea01c437292351fb2042c08e40a184b2071c050803b08a102866d182b31e4d01e607a825900c202847b58ed512ce0554810922b003a01e20aac13f1fb1054e21d809c8143062404480f504b201840e3835d0d8a00e400184b30c4208ac0b58043008e085c0a9874725ca494c1759271275e1bdc0aa80a10a0203d411581c704b2085c92986f701421ef42448605087a1c0c6e086528c43071c0c4808901ea09643108f5f23ba46ec4008f8d0206) (q (ReplayFast.packedGroup 6 0x4ca6c9c72310691f463e891ee9b2342b41f290bc9b1f3b2c85a83df2179036606c80c9052535f630881f110320a9a6bcc5670b711f463dd87d09ae7103c0404d71a376007c10343b98dd21e541ee83b9000e01ca12dc18d04b535b612c87769ad71b4c0fe4d61a3fa0cf26aec1c30f87099c0fe40fb8f861eba027c04f01f52f460299224926b1e243cf492784e208fc148492383ba081a48cc4ed02b104360c8810d0265244602f81990d21240e1b886689203097c100473d832204340b4813f0e7903ee07d807c84fb168c04685f5038e1ddc0fe87390e7e09f437e863091fb06dc479c747101d1ede3db877c918b1c1c3e348c380d2082401680e2917f0dec45ac55d0af122b628a8556914b0dec3fd48238a0a208a450c567116921c614f82aa90d7184c055824e90c70e141c9803690bf0c545e8484b911e1864443483f8d0a1ea635e8698814b029443841bd8f5201d20c1c7bb09a102966b0886b030602940de885f114a212c047809109ae228441f811b024e35e242fc023014a034c068809310c6217c1098331063643da431c02310c605346b5486380460c6c43182131231218e06980d101260cc487b42318a1a046c41341bd846224d430c8932830708c4431802310d60a644568183123e22dc0478091037a35cc43241bd91f6023c0488099029a3d020c1c9271266247c27e88b70c02084c28b891f05fe023c04881bd029a060c43248ad8462218c45b892710d622b448148b58bb6162a456c9330a0a19bc45648a98b1a199415348638d7a35c2427c84f1e6e10c4799484f886e10e482245ef8cce0aa22f6cb350a9508c601185ed0bde22a4118884f11860534049809120d6084c46242319ac222fc01185ed0bde22a445a886311e608c440f8910846319ac069808f012600b40488503029a0a6417f906b1e82402c11886a30e3a0bd415a820720cd23ce3558d70916b17b42f780231152218c45a88f30c322402456c299115923ce109860105320bfc04780930a1a06f47b381711fad22d647e85ed0bde008c454886305fe143433c866b116a0bc2458c66b1af922b618d81e09153029404a8093106e146c47989111246084c20b90fa912f1c4426148938a160bc22f7c5ef1b12218e431861910bd17be2f785ec90ff1acc433c80d101d17be28482ff0cd617bc359880d230e21aa2f7c601110d17b6011889710ce22846c4884b0a1a0c0414c86790cd6025404991f9101a1acc43f8807116217b42f790fa90ff12c44544867912e008c6b088a910fe1464288884b029a219a43fc8a9012220fc41b884b029a402c09388a490cf212c41f8091115a06c482c4837811e02440c140239ac20b94449802310e220dc43348498d461c749a7483790d621fc069802d040e0d0c6c48837109123de04780930c2235b241bc8f71aba0bbc41b487f811e024c127824b0bf2184444781e3110e21fc435855d0b9a19e48cc4d89811e02440be4d878d5e093a011c02310e1360e04780911ae714640c140a5811e0244052490b9f7605ac78b48478d461c6c0bd4837811e02446b98d5c85e3186c31940239ac20b9444980231b0620dc17888f710910bc610982ef05e2211c4628d69024e242a41bc0c70036024441b82132376211c42f89230362401c7d381411d7520de04980912012024c048905711ee3eb409f88369b0b15742bd4d838d7e08946b8c0d301a2031c1488331069923de0498d7111ee05ac0b88fbc91ef35c404780931e3605a47a848bf81a6034404a83310015029628a81808047034c06a80d10046024447b80a5117d23de17f866b0c1a23dc6c0c6331aff1a6c3c94d7da6fa461247bc08f012235f245fc2ff0cd6023c04888bf230a1a6c47b86331afb13ec0c148f78c0223da6bdc4b1098935e67c98f1102d63e526bbc68323ed35d62868683024e046c26891f1098935ce6b982b51f26401c0ba8f2e9ae7023c04890551f5605d479e41bd8126024417c8deb037935c6047809301223cfc82b81751f5935be12780d3018e0a4a175c46d05d535b60f882509acf0aec6b3868c83c30bfc0f049318cca0aaa45ac8b51262181c45848b58bf6180445a4d5d811e02446adcd5b1ab935a633c8d689ab7356c7e181711ea51b6636c88309abb357482d4d6b811e024482c8f4102ea3eba6b4c2bb23f2359e36f88169acb148c2794d638dba13126b0c02b01a204f26afc17502d23d2a3dec7bd0c65202640484c28d1f19ac3474d5d9f6205d47a14d5b82d205ac7904d5984e207641044d5787ca15dc57b4d35a47204b2648c26d18bd323e58c8b0106f22bba0f0c60104261a9498682f283bf077c0f0866899071d8c3e9854a98fb022c12b869098bf074410443ef86c20fba62ec10d1445312e046846f0e49311e132819b259530d60e181e4984f11ec2534c21844a4f6a60ac5d10b9a32e2600c5c70b96170c6594be78b9a15fc5ebd1970d192f46181833c978b016411a4bc1886e10c47914bbb8cd6461c181937c97470c0c13d91a497371b6c40940e781ce0ee25b6c77909e500662fa8018966b1c6435a4a85812609cc0714a6d84ea081a535c109021a3c4a512c1150655288e02f92bc9433016401b4a178ada284e34486689423095c0e28227042d282e23a85970775247607080cf0412007c03e49158c720a1a483c19d021e04f2468c483079d) (ReplayFast.packedGroup 6 0xeda764c2e124053af63e084f29d7707cc1554eb7896a147c8f74eb586ee2022756c3930b1d3a9654d827b15c13a8e240842699e3051c0bf4ccf8ace163a660cccf19811f563ea91f8873f007c01a839e9983330428384fd197d3306660850119e1284e2b38a129acb12c46b242f18cd60bc2730c6790cee2f3a5c8ce6108bd2e3e5c785ff0c0217ec5c84ea180be4a8a74dc52518f53a6610185b49caf183c72b4bb38a4a481a5c7cb8f19ce18345d94e978a12141c52847c58f8a1cd48f74b8f8c0a181c5c74d4b8e6a1f125d4cd4b0c0e180c5d44d4b9a96182c5d94d058a463412748c6890ade19a2747c52b0a46345a745ce8b1a5e140c53d4e8b89fa14245384e878cc619647434e8989fa27aa743c2030b793a162958d0e9d074ca48fc4e8186ea132a6c0c66b1b01336e66d8a550a0e29ea66dc50f0a12336a73fc50f13d939f63ea880e97af17f45eb88b49cf7182c3594e4f89fe393a73cc37b116a225e44b87e29c9f0df47274e7786fa0dec64b4e758c120df44044e7186fa1fea667c4ff0a1614146674d71820235c2737c6cf0f2d39b66ef8f189cd7142c32947df8ab619d49aa43998b2616341cc87de9cd31a2416d48098cde202205ac0550169240e1b78902971b17f45c64cdd99ba182c3048b8e99bb2ea43068cdc971b18042ff8b8c998f01540574a5f94be143c6634ded862a0cf26d0c5251b4237b2733c36908fe109a732d1c30af527260d981af1391398e33d852b25dd3986711847908c126464c88a329cbf14ac6894d058a4a341272ec1af062a1d1a72dc67705e139660188033044603847114e3581ba037c72c4da9890e36a2462c7110fc51fa63f486450c8e17dc46284f68fd31a943f487c11c6900a602180289cb3088c01a8e229caf0e344504e5585b20674087815c9ca717642b38e5099ff33fc6814e518d0a16ca67fc61f19fd32e630c86271971340630c86271a01393e258843d23ea130a688c52b1a21393608d936c895712ac40746e18dc247e2724c37b23c939161c685908e8f1d1c8c34e438aba390633991989c7f09ac1494e3d901a1a324c8c1b1132138ce3368e32917f173c45f4e3b88120fcc2db4e338bfa15743f4415581de055213ec25704f9215e33e88568093016402447a183261e8204dc0f501350ee607983b8922b03e448a4c4780c2311a13bc19904ed027e23a809e80f703cc03d4e138cee384a706c4871c1935c61368d708e870f7c3a14919832a246245fc5fd117d30d601f8c34982b170c60a415381da054a613c105184d35d62578d7489f312d427c44f589fa13d23b7c0f70edd1d7e07a875e886b11b421a475184c61d423a6c0630e991d2e0a2874a9c43076c710437183420dc26fdc1a102b90276021809c9b53146c6d44df7862a47fa6f6c505104d37a6044808d1bf6476c6fb808b1bda4e946f4865d0caa38ca71cc1630066491c06f8e23033e002a703c1a11c0d195e2d386569c6f168c6b54e358c9a13da719c5a30b7a2202717c483062138b624985489c570234484917f122d1b7636e918a9c5307441034e2584da0832710c2bf0415387e0e8820a9c37180c2bc4e198286072a5cdc6411736203a70bd23900e535ae1608d6a9203071c4804a4f89fe293a70ad1450bea43fa66fccdf1c2a18143018cdc9c2b337c6a5860919cd337e2fd85ff0bfa337a709c4af09a5293e286850b149d26be4d78503128138464ea89ab06fa26d265ac5cf1969383e34483cc9a93173c2e485d31a9138361ee87ce996f187c30c8cb69c171a242b385b29c132bfc2e38af899772bdc65ac5d316952bb61be837b15d932be2e085cf0b9a32ea600ccb5180232ba703c117065538160e1826503f5380e2b780368a770d841d7421d83b20872026c04d07c215dc1bf4371890214ea16ac09500ce0b5416881dd0cd20dc401b46578cae197433181dd1bff09b41044dfd8d861cda6fcc057015937d60808d729be7020440080cf0042473a6f8c6090af137be30491988f87168c3e14deb8a36061204dc1750135379e2c38de585360aaa6f1c5170995378627f84b10985377e0e18d6c966b2cd42a64ddd831603d45114ddba72e494c63e4dd9855e233a6ebc343065d0d061a0854d0e321e026eac60f2341374e32c866705b9373e22184a68aab450c2fa90fc8aa715542a986b09b9b06646e5c4cd025d026e119809a9b9309ec18183408f9f1f3c1f183e522e91f3e8b183e722c91c5633b84cf0e2a1f3a04ec17501d2027203bc04301d201da6e3c58b1b8b198c2654dc39d8a3b2c1ea8ec69b670f5475b474387b636ca36ac2b50e8505560a1815500e1127636a849c9b83084c8ac4dbf81e209643928a230dc6000c0384dbd838e1dda6ddc25f25c536e6370880e9b6f4cbc0fe4db59e0e10e474b4d7b89fe35ea6d9c3d71df936c62ae85fd0af536be2b3858c8b77156c2bc41cb84ca072a2dbc5bb0cae16da6d6d02d0286424a03bc17500ed36ae6d5905f02e23d5a6d5c17502d23d1a6d4c613015611826d3c30f240931760c88c5c9b47047c74d8e8d02d63a6208fc11f1d2205c475d411f82ea05a47474077813a01dc08f4da18f6a1f4c282854a8583005c00282c09b3f3a8c1ea8ea09b3b13f49774d9b87ba0f6c787414b86a6052a6cbc13f1d5936566ca8143028a3e626cacfc102824042099c201247e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1c28486b2a1cf19ec09383150676439c3be512d86fa22d25f3c60317cd04d607c8134a2571a2416e512986de388a893c7fb1c79077633485bd03ba449a408c01f1021449e13a82cf040d448e181833aa24318440f88daea23318442c643a5874a13541d0510d80ba017c0318eb2905719dc28f91e88d7319ec41586b8a21312bc33d93610a4a20aa49ac355083e24d41bf481b80aa206a0f2c7370d860792882c60f0b25440628c84ca85af196416b50ff84b2166c8564bd598560c6c5ea4e3788ea38da87ec18d01ee1c1287dc47b079d43de8ac830b240143ce1bc8df0a1cf1ccc39a82bb20bb19442694f558cde14343594f459e8a05c40b48f549e8b3d140ba905c9f6b3ed479250e3804201f286fcfb302d63f127dacfc702d63ed286dd0db16962d5c2e08b50a1b7436c5a485c71689436e2e185cd169d435601f8072a1a700bc1d04ffba0060f747fd415583160552867c6bf06990fae1f5853a9713181c3018b88a193032c06f84a69f2f00748644eab85320bd274ec1a5262533367cb8eab1d392fb604580891e7d04d612e8134935b26b4666812717d9432601983a08dcf095c143404d8876027402686e70df143067e98fcf1fce3fa47f885770b362d12296c1030a5929d6308858a946b43042cd90d30aee452a4a3ca75128e06dc51a50c1a18215dc87250c583b209c410350c39c52014485dc0cd237542e623f836905d142ce2cc8d5d0e7e1bec2ea50ad875a0eec855c011002e1dda850c6070c0218c284bc50d05e1190613c86408ffb147c3fe508d88ca126a843c5090bd93996336868f0c9239926f6c3051bd9420e16f9202a0ff0c04359487f8cd60c04287887e9fd70b7c259476b80b23faa279c76b09e541068208792a0fb2be457d861715f941de3028b0ca0e717ec2ff8b0e8db319f436c91fea0e3184c1474e1d81f2387205fc05d017d111e0818065034e111a836c09304e2038a03cc3eb00f137ee0878dfa8fd706643f54f97828a050c7cb506b81e201d2834c697202d419e1c786111141419633d86d926c1418691782009b27364c7db505f8a0e1aca25bc109096e134282dc47503861d22716c5071c5941661ec91689d0714147415057828204fc7675055852e18ba6b1cd630d19411628591e4a08320343da91e481370e3c45040438086026a48ac25d122904be09f812e9f3302ac7cc50398d7e22b245ac5fd11691f9e30787e6984f0fd46134783a3b6002a22dc05f252507260c681c888b3116c35784588e93168c3c187c2825f062c09743b987c6010403940e78e761ba4038800503f900560a183b907ba472c3a480150006039a73dc66d1cf540b62808632a04f0a7c154502183c615fa129c25304a20a24111501d8a4647fa80ac05702f94036047809508bd3f06185833a9f57196432d81189e8315a41c4858a9d57051409f8eaa92f30c3c4bc45b98d1216e2747c39b1f8134be25e832a9a4b3a3c7a08d2e83c307846924e9f83e63eaa6cbc29b142d36566ca8ec11b2e3a7a216c433085a0ada805c39508c140261c484bb09953fae04a8feaa00f2b142858ac6a00313ac2db428d81c20a327ffc05310013e5614f8f94851b033c146442da44e4d1c115842c82a74bdc02381529ff3074c1104feb86c600da097c109025d3f8e1398222842f17d410b4fdd806a00c4195924101be3f66711800a82b7056c0bf4c5d899a31727ebc66b10fd3ede17e830f06793b7e76f912307b244a27d5cfc305512f663448fbd0cd12aa67d58bd88f430c3c5dc410b82161e8242dcfb710b62aa27eac2db1fa3044c3344fc9a2ee366c8bd4fc3853a0a7c01b4fc187123eba7dec2a11f791e9e02b87a69f7b0a8c01b4fb7862a0c6c5604dbf80c236fa618c64b09852f66618831b17b13ec618782fd0d724e5417b4faf90e20aac14e80369f5b0c2c17e8746938344b48b08337217d26ee15682ab05360b9a16bc66705ad1bd618786f4937326e44e0852b13752f36611831b17993eae18a830f17913e9e28a88029ecb19cc7b24fa185460b5a7ccc51b01413e56195817c9c13382457e4e638a02398a449c66b11253ac628a853c9a97411475883dd208113c634184b5082e14042958f751a9613c2108c211082617da7c9c3610799354e2e28d529f1b17442e68afc9f132d5430c86271aa53dd62958f749a1712c42578d0a9f0f186455e4f7b8d1216d263dc4b1095e31ea7bac4b523d93af675e86a49ecf0b9c1534f658cf619f45fe4f5f85ca0d2a76aced5166d1f8e18a87e29c0715b47014f599d2200da5cec52b17393d5e1c384ca9ea717347204f5180b20e847a5c03503e93d1e33d81271bee20ae41584d09aff33c49cd46e18ce61b82418d3611afe20c20c1c183101536162fe8d849e8314946864ddb84ae376a6c2c68d232e361279ec7dd270a361273cc2e70551320e1d485b28d970c5419d453382ca1b2c2994b6d8bfa173c73c47e38cf612d42958b6d0d711c3638687e2975713f4641917e966b124c59a4ba9975217ec30085fd17553cde29185251a1504a629181289373148c29289b89d37148c74d4f33824e40a266ec36707412e365c68cdc8f8b12d428f87c527353cbe1be8de1118a15fa783c51d1b713bc638888150f251bbe33b86ee9dcb044c20c47d18fa2152276ecd4b22fd3b5630c8b389da712041db4ed188f2) (ReplayFast.packedGroup 6 0x3cb4010803900a2014c834852d1e463cb479483e1020202041fd8f2506a6282c3c886c706fe10bc2158ffca3bf119c13680f307ba47b48f0803f23bd47b603186e32642493c1dd85951ab208241068f1b00620b4c7908261030e064c8f4c32b1e2547861ee9184a3bf3c5c78f82c92695475e1fe8f2ca3ab1adc79050b39e2e41a485951d387a60f941e583611e45473607080dd0d6e472629f8f2a8027065c02f82b502664b2c98a932f00260802099c00d001e04ca086c201247e043286acf1105a63c827e8c1111fa107160e2825f03f91dc60828f292392040474681051e523c543b88f19019a435479291cd0411435678a81011d1a050c0c5808b00ba041479480e507ba435437182630e49473601a80cf05d14726232846723873c9c85c8f248ee3022c12f846b0ee147060a1813ca37b133409e51ad88d246b28dbc3f31e5146ce032810101c546c60b3815c84c3022c13092ca8a5f0da429751ab9e3e0b2478c4a1986ce28628d4cf1f233f0b24788519da33a37d48cf8f1ca34f043c9da519f88ca03dc031808d04ba467c795818f0e4a1eac31c876ea33f467c8d0c18b03123c449a98f12a33f0974031808d08ca03dc3928465011a103c8ee8f171cda3c948cf854123a20202736c8d10b2a16b4736519f88ca1eac5e88f2317820f5424c519d87aa3c8c02983d3100103e678e80f904ba18e46ac8283044e3c6a024c049093d465e1a18f1e827b04f478841db83a2076c155518f803e00d41fd91cf019e01f28c2c0f300e939be73783ba8a4f089c141428585923c7a024c3dd08ea1d049c083bf00923c9c29382851e5539be73785d4a2ff0f4c1ed8e36a1434314751c2c31e3d38de2758f249b7b022c6de4dfb9e361efe4678f128947061c0c784479c4e3caa1b8c10306e20f4c0d443718fee128c796863704ce11d42d18dfb0ea6040c0328279215a0a1c0c383171e421efc2238f2b0e9211f41ab8a8506e23c9a70ec09f1e5a376c8ee8e8c9bf7168c23a92c5265e0eec00b87c29bb703e4133842587ba38da1b8cf1d1e36097c1b88e8d01e238dc1ec84251e450dc678e8f1b04be071c2d181fd265e1d4c2518f2d0c6e0dc4790875f1e290dc623a83711e563c54508c0f5031e1ee21b8c47914223c541b883b69423166c045863708ea1d643fbc0f51e290cbe0d38f150316488478840b7816e16646dd873f0dfa0cbc2fa87f1a3b63c9a3dfc4770f721bee0c78f14888f07040e38fe31e350cbe18486370b32212c12c817308d611dc7948f2b034e1efc00281c71e3609cc2238e8d0df601d40ff86eb055e1d5c99a832e8f7f18dc2cc825903fa1bee39f86fb0dc2175a3dcc6370b321d64045800f1e361fc41398225043d1d6612c80610eee48740e081c7044a159478d472d8b3206f48ae470388fe01ac2cc8a851e36071c6dd87f124b6089c3718f171cce110c791823d0f723a320dec001001e06f22f6c08d08ca4efa1b8c18b03123c447898deb1bf50a160c3863901f2119c14283bb258a1ebc70e849f085e1504751837100663c4c0c981911e423c441adc2d302790a161a891be84533c4c0d6c1891e2901261a98f2300220d4404f8f2d04ba18e407c846700c61c1434887bf0de21bf4929842f093e06b431885950b463c640248f171422356478d41ad8a0e0d5c1a9835b002e004407c846700c6362c2ff84410f4a1c0c37f86530bee08a414282fd1bb5027e3ac89150eb2165c1ed825d0c7203e423380631b160a0c18181ad07761e5c96286cf0da21ebc2ea85d7013e428470e849f0a0e39ec352882f0dfe17a496583170a5248120d6c63904ba03e43ac82830606165c1ed846700c600440d683bf0f2e4b1436786d10f5e4b2c2eb90a11c3a127c18b85290a0e4bc20d6c0110c72097407c875905060c0c2cb83db08ce018c6c585ed0f5e1fdc9658e1d093e42840d645ed86a63c8c00b80070c72097407c8759050608942cb83db26424cbc396807503fa17547468f190ae6014c0b68f17044e087478d41ad8a0e06b429385ec8eb3165c1ed863901f2119c3a98759258a1bc450583bf1c3a127c1a883570a4a10bc7938ea31e5545ee78a8189120e3c4a3a8c08123760ff400e8f250ea204f28bcc6b71e552f561878ac697872f5418a830f178545ce077931c9feb2f047fa4ffda2e63ff421c8f28a2e710ec2188f2681f703cc07d908ca2df10c449a516d828604c28b4c0210795458e084845a8f5b10c484685f50f5a107420f4751855e1d42846c4312119457613393be92f73564648825092f325e44bd5141a29a45028aac5050a1227a28a6d14d036e06c44f1514d95c206bc4f6514192c225540d98936a27f04540ae47a1862a1e82510c30505fa288277fc3dd07aa3bfa785c1010101227678583df22e5214e429889c9e7f19dc4494b358a0e2cd2476c4930a992396307913e91bb12c408d84c49197461c8f9915890a7214c47688e511ba232c1098099812a023c049809101323dac79f8417029a235289fc517072a40322bac57505e1414e3518fbb8e463eda7dac61323413ea632d86650b652e8e3038ba28f9f16fc1ef87ce9217242c7d44f4f9e9e414c0b88fba865b034c068832c9b5736ac7da50699e2e15dc7915011a58a0eea1ccc60f07313716307858a8fcf145c1ca8dc50fcd15ae834901083d715ac0f587e6a273)) (q (ReplayFast.packedGroup 6 0xb5679282e30b2e0b52171cf2506a6119c1e983bb258a1ebc3b7863505ab103c796405b9e463c941a9846700c602541e981a30026120478a805b00ca04048d993f1077a09bc78c8f1b1e42168c0c6901104c1016e04a84811e2a3c9479183d30026363474682e30b2a168c78c8c9104da4fc478b805b1ab238941048f1b00621dc489482d51e210b8e1a9846700c6068c0a583bb02861e6478f8f1123be3a749a98f19058a3c4c1338f21011243f2159c08d043313ac79342178026375a10ac40d020a02020fcc6fb07ba068c23a806304c6022c39286e3042a085c2d18f19192207e210bc08b04c611d40d183dd2535085603181a30d2248bc382879907ba004c2ca874123e2005c7889313055e08048d541a584da0a4411286570752363424080f11e4e4e043c892e5083a06942d582151e36098c2fa843500f6086418e814f1e423c4c70381dc842b120479393810f321bb41ee81a3047607e61598f16834b3564104819d9e3607040c3c263042d03c62ca85a31e3209b47128293052225ec30885df05c63c7a073c103010101be78a80f5234239b48ee8f16804f004c12a825d23663c72009c0e700de009c79480131e4a037c1f190f680df009c79481a300de11a479580f123ea3a32078c0271e5201bc2328f2700263c941fd84ea80df01bc073ce8d00263c941fd80e680df3c540138f29034614a478c80f1011200040068f13033a067c7888f210286385c03740f1804e3ca40d180f10a523c640c3915c834703dc78a40f18b2a004c79280f11d1a0fec0098f2501be032c87183ca81e316540098f25030e037c0d180f107960e9c1b08f271e46023402080be834714a478c826503f23c848f9920b0e0503c60098f250a523c640c3801587f21cb479640138a523c640098f1103463c8413280271e523c5407b8015084a3a3200ac0e7004e3ca423380131e2206747898089030e14a478c80611e2a03dc0d18f2104ca4b2c96280148027009c79484670a523c6403081871e2a03dc00984cd1e56069c0d08f211e2629ac13282b501124b2c22d92c502863a34073801587a6103c2028f2d0f9a3c8a009c0271e523c5407b84670a523c6403081870196005474680131e42067c789808901e2069496592c5077e0f4c04041a58a5204c61338f1881e3009c7948f1508ce03dc00a8e8d0a523c6406580f08027009c7948f1508ce03dc00a8e8d0a523c640658265002603c62cd8d731e59009e0138e8d0816009c74680e781960202013c5291e3201840c380271e5a039c79081a3033e069c8f98f151e223c4c5358f2b01de022407881311e4a11dc78f879b0a763c747918259008249f2098c0e71e42067c78980891e2a03bc0d38f2b03463c4453591f30a523c640c380dd08e613346e68dbf18ba472c78e825f0dd23c6c9d48dcb1e2d03c61e983ff07ea3c8c79280411c2e3732073c0271e5a14a478c818701be032c06e826501e23c440ce81a51e263cac78a808901de48140738f1d042a0d64393813086b314a478c8061030e11dc392421586661222073d2051e2a03bc0138f2d030e037c065833701ce04c60df8541081212a2073d20501e23c4478a80ef033a3c4c04481a51e5614a478c826500c2061c39386c90e4a039c239859523de3c92078d20d0a523c6415a8265030e037c06580dd1b1a03c410a81311e263c540d080ef0daa3cac3108f1d099a3c5c1ac8f25048a0fcc2a984a881e31c4c91785291e320ad40c380dd039638140a480f11e2e3c6c78e8dcb84760d62013c02708df03bc78a402788de14a478c8187004e3c942cd83df215a099479091f31b96482e91c93de804f481401351f383463c540a18f10804f0fcc8f98f2723ea3cac23780df004e4f8487bc3111e45009e04685291e3201840c380df01961b8c374932124da009c62586c9188e097c12c8f210346067c3818f151e223c4c2548a6b09da15040ac81bf05fa43da396c2670e59077e0ef822288df02ec8fa8f2b08e611bc79251f58a523c640c381a5034e3c4470c8f2088df11bc8fa4e199c323c528f7c46f1e4e47b61f983a69cdf0f9c9054dcb830e068c0cf81a71e2229ac6e58f2a8e07068c0cf8f150e063c42294c529050a47b2294d1ef019635cc0658f2d0a523c942cb8e6e8a533cb48f68f1100be03740ed82090d8e1a242d78f1d0c6e3c7c12e8f1501ea061c06f8d8d05860afc79086690ebe1d3c1918528a4333a8c79052138b5a0822907ce8d241b050c78a4e6f9e5a46ec363808100a2014c78e83d31e4641a429683531e5218fc2338e6ea3df3c548f78f10a41711a405f51ef9d1a050c077818723ee47bc9058001000600fc22d8f1704ba098c78e93a31e35482e0a191ef01de061c9058071001a34d2905d20500ba061c07791ef067249f47898269033e3c82902cf1502863c440d18f21034a45e2900c511099547de23a846b08e23c9479491f59e4e47ce1f984eaa3e313341df51ef855e47b606e81db040d1c0e2f88f128dfb43140458f1a8bdb08ec1484529a2523c9a0b9c2af040d02de035884b01c62a1412a827504de3c6c78c8f1d0116071c2cc81fd01e235b439f80b70dfa0f9c0b98f290bea1c0c79340f384ce118c241847b08fe3cac7948f2707ce03cc2f68529093d0d6e01881a306b542861348f2104c6428478d4a0ba18a3c6a363c1012376) (q (ReplayFast.packedGroup 6 0x3c440988107003a00c407080cf08c6120c23f847b041e3cac7938f291e32066404681a30222288c00a807d241d00561e983fb002a3a320d6c3f91e59044623d8f29034601e4788805f08c6120c7958199026211fc793808d0e4a1b8c05d8033024e0f341f683fb1e460ee474640bb80f23c4402f8131006602ec231848308fe11ec7958f271e52066404681a30e0a1bc408883cd07a60fb41fc8f231e5a18d484641118176120c79580791e22118c0cc847b1e52068c083813108fe3c9c046931500be1c143788691245e033c00e8595078a01f474681111e5a16b40ff8f1882230f9c31a93f8817700cc8e781cd23961ba41fd8e8d01763c640888f1d07da0fe40d68f228223004c088826d0a5102ee1fd8e8d039a472c3748713245e0f4c098825b04aa3c7405d811084ab0f4c098825500e9096e8358255800a07ea0e6c0791e2214ec03c8f11020e04b41fd920e82cb06f4158411180f23c4402f813100660734136826f04d63c647908f1b032e022c0b292cb0346044211ed23f1201073603c8f110262041c01980250056004c6c680e30dae46cc0728f291d1a3c540a1818b025a116c8e5808900021ba47898073022a045c1e983e70ee63cb20acc08b00f23c4409881070056004c0cb81591e3a073478c826d035246cc7468f15028608a4294845a845309b40188172839b06a403c8f11056a071c0cb808b00be04c401981650e8a4b2c315821a82b301e4788803302b23c6415a81a904a905660ac81a9890645e20accd8d02b23c4c08a81170b6206a20b2d32f039a24020acc10700f23c440cb816502b208f41148f19056a00cc12ac2e90b2a240439d93c904b63c5211ec48308fe3cac2768f26845304c403c8f11032e017c1148c7d0da206a42ca85ad23b63cb479386370bea18c2105c2af041508a623887f082cb01e478881970116017c0989271032605920d6c23d1e59064e231803308d604468db91ce80f3064c03c8f1d04d609b478d8f1902221cdc0d685951b7506b60888737032601e478e826d1e3209ac78d81c7035a1f0c79241ad832603840d4c03305d104460878f13032601e478e826f1e4209ac78d82ef04da3c640e380e1026200cc972821b0bea1dc203cc0791e323c7c164876e80f31fdc0d6819301c2043c7898089026200cc03c8f2b08ee08a474680b71e4a04442ca859923ae0f2a088c0b71e4a3c5403087f70d221d5c0668ddf1b7a3c5c78d82731e421d7c31b91d7035102de3fb85a31bbe3c5c70e83711e5101e63fb81310066007401880b708d611d423882851e523c947938595075e01e429785ab07a63c8c7468f2d0c6e08f485986eb0eae1b3c1418c210ba902de03087f7035a064c0878f130112044c0888131006600743488757245e02dc79082291d1a3c543af86370c723cb42a38f28845306b40878f13011204c40c980e10066004c1148f250b460ac4157931284530ba48e7859507a64efa05bc7f701c2033400982730f723c6c79681c70ea21f0c74680b71e4906b60878228816f004c6c680b71e5a471c17441938e7e064c79381958066388a0c9c1ad1e4a11c4015802500261cfc07180e503263c8412a8f19021e3c4c098803305d216540ca91c8835b095478c85a300560094009873f01c603940c98f2104aa3c640878f13026211b40d6808905620abc3f041958112065470082b08e7f29ac78d810f1e261cfc792848308fe3cac79384ed25111cfe6ac8f2904aa3c643aa8a6b1e36071c231810f1e2604c400e87c30b461cfc6de8799032a1f34795835709023c9a6acc75514d63c6c23182551e32043c789813108f611f47928f2b0b4606546de475584aa043c3aa8c5d88de3a323aacf1303463ca423c8f2708fa3cac276847b1e2a03d478e8755042a16da3aacf1903463ca423d87551e491e6e3cd8f1e8f9b118c06783bb0e821f32535c03104451f3674683d300f91dc67118f26832700940158013032603940d180e31e5211f48bc428588ea11c48e14193821e3c4c0c982551e32018409880330062088c78d81c705de0a1410d85f51e4e46fc8bc4285811204c497291f7275d095614282548b6316bc2d886688edf004c989472d8062082212ac031040d04c609882550062081c098826924311c0e1888f248df7066c8bd82c51e411b5600981368caf04dc788435b806a0ba485c83cd09063c9c04686571e320fe40ec8f1b04c6074478b8f2b03463cb41fd8e8d007e39bc0cc819b1e220d6c7904657811a120c79583d30346018413383f91e5a18d478a8621831e46b2079c59904ce07f439f86f101e516ae1fa83ae840300c4009813d08d6068c2ca803500be14ec1008f1903b216b478d8f2d0116098c31a86910e4a1b443d586310bea3c9c23f8427085e45fc24d42018a76068c0e0802d0026099c100808b011a3c6c793826b03a611fc78b91b31d1a3c540fe814324b61b8c9d4420184ce017c23581a30382004c965932f04020ad478f8f2104de375a29dc18b1e290a861508e871d21043613384cd0b460432294c46b08ea11c47948f251e4e025436b4473832e017c0d1814308e614a4371932124da04b400684648a53068c6c683b91e460d9c03983d307ba0f9c7928f2d0b5a0f32239c19700be068c0008003025a4a54232c46b04d24b2a1accf21031a3c5218ec4750b460eea171c26b1b95) (ReplayFast.packedGroup 6 0x3ca4067805f1e5a0f1425c808320d211645e08ccf161101be013847f1e4e023478a84831e56063c23d8f290a8a017c79686350346118c067825d169e22241e2849d01062f02013c84b0026009c78c806f1e3a04049f8406f804e3c640ed8f15042a3c840c68337012e3ca4235806e812f040c1fb808080df017c79686371e5222344448134804f009c79591d508ee017c796884b1e2a004c5088f1d04de46ca013cf15004e06340c48f21065e3c4a013c05f1e5a212c0138f1500de3c743fb8637012e1d7c79091f70f71025e030884b00ca00543a9874f265e0c8c0fe8d5d1e4e070478b836900a200da037c84b004e01940098101077a46cc78d826f1e4201bc15a80171e2101be03783331b761cdc97281c7061e4e5c112828e80df0054009816f23d1017e04b8f1d00be039c0cd8f2880bf0ff415983fd01ce3ca423580971e3a017c0378f2a80bf039c79481a308d6005c788805f012e3c7412e8f1503160ff431c8545093a08640738f291ffe2f02105c3fd0b5a24741e740979e16025c79180e71e523c541fe8f2505aa4674795805b1e4d039e20680e683ff119c1ea87c883373c9431c825d1e2a068c0cd8f191c3a168c78b8d5d265e1d4c141875f0a4e089479092271e35066e04f8f2d081e066c3a992c508ce02045e88801019a3c8c00f83d506a608242ca83ba833718e478a89150ebe0ccc7908f1f058605da00ccf1d0c7e1fdc23f8f27041207440ec8f1700323c6a099c1990336435207dcc911e2e00fc099847f1e4e073479683e70c6a03ec791836107da0f320e6c35b242504ce099801311850726009813327e105ce0a191a88267389478a81051e5204c678f82af05920b0c16582bf1e2211cc79040b79e3e041424483450c260a4203cc4a70a2612a2012c2d323a9005e36a8015802a3c9423a80b71e56004c00b81a302663ca407086cc802f01e4788853b02e63c6400a8f25039a3c8400b826f04e63c7478d808b038e168c6b64017804a05cc78c81c9055e073479080151e4a168c0b98f19002e3c4c03c8f1100be04c40188dbd0eee3c6c0e18565119e3c5c9d182250666487c78e41cd80f23c440b98f19056a07260e481731e32005479281310b460ac4012c0b71e5600940158013011a3c9c24081cf01c5072605b81c91e5505ce05b8f2b02e6072607080130a7d05ce0b980791e2207240e6920e839305cc0e48e8d039b005c7898117002a3c94019801d004a00ac0188d8d040e08245ec85a71e5a1b1c04f8f1c839301e47888173016e3cac0998131020e00c40e48241032e3c8401881fe8393005479283dd016e3cac0198013011a000479380730902109c3768537085e1bc42a0849882e702dc79580131c4e3ca2099c0250056004c07281a301c611f479440b7806202dc78c91d504ea05cc05b8f1923aa09d403c8f110332005479284cd0262041c09993150327022c1074133806207242ca8208816f01e47888133056a02dc790413383263c7400a8f250b46073403c8f11033213340988107039204cc98a40b783263c7400a8f250b46073400982af016d073600a8f2500f23c44083826b04de3c6c79082b5047a1faa0c9c7f700f23c440cc80151e4a1334098810d8b460eb485583c0802f064c78c80791e22064400a8f250262168c23a8017021a3c743fb8229056a0734790410d802e038400a8f2503263c6403c8f11002609ac1378f1b1e42071c15a810d04523cac0d186cd1e51005e00a8f2503263c642d180791e22004c10580170fee072478e82b51e4202de6eb8f1e802f0054792847503263c642d180791e220644044805f02621a44382922f0f3208a410b8f1d016e1f0c7468017000a0f04093927c842f01e478881931e3208a478f82b51e42082c10b4229802a3c9423a80791e220644098808903263c642d182b084170054792847503263c642d180791e2206440448131055e0ac40e4c0151e4a01e47888107004a00ac00980e50346038c794847d08f23cac13b8f26832700c40c981c90fee37fc78e41c9832608a4018825504e209d41368f1b1e423c7410581c884ab064c3964229802a11d479241938062064c10ac27503ff3a8c103419383263cb40ff81a30fee3ca478e821518b907fe2ca8f2103263cb42d381ff002a3c9423a8079028e3eac78881910112017c098810700660074012802b0062004c6c68705262a1e642668f2b239a08a478e86290b3a37d479482a317b20b6474691830d2e4e042708f270806016a114cf2103fe005479284750392083e9d28f1a839301e4788808900be0bbc0e48f1483ff0054792847500f23c440c8808900be04c408380330062004c15782291e3a1fdc10390c5275e038478d925905de388c79389192391064e0a3801500f216fc7d58fa90b66198c08c415988f63ca205dc115022e16c200ac0791e2214ec03c8f110176056478c8f1f056a3c840c980150b2a0abc0988013039a07fc6eb8f1c83ff04c43fb8193002a16546de8f1b00f23c4405d82b51e420abc3dc8f2d041e1d640ff808906661efa107c0330c7216ac79441ff8fee1d64143800f1b6e1d4a0e6c26f04e63c7478d87f71b7905660c9801501760abc03c8f1100be00c42d6859d218a081c7968f1d1e3609d431b87f71e42065c0ac8c7d06161d5c37341119e422a1478d401580660ba405d82af00f2)))) (q (q (ReplayFast.packedGroup 6 0x1d40138e8d00ba004c78d808b04be36ec997922f00f6020c071846309061a4479580a18df6244478840839e36025403c8f2680f73c6c04581a3004e3a3402e826f1e420d6423240798bea221a02dc05b1e39019e78e801300de3cb4012847b00f63c64033806b077a3c6c0e383f5095201e46138075051e41c411280830e6e4b940c387f081070a3c6c681c51e2e200c0f885e680f709b42d688c280cf01bc796802508f60fd46c680a1002601ac1de8f1b04c601e4613842f00ea071c148826f01063c84222844d1e4e3c8c23885f506aa107c3cf87a3265e494c22e8900804b01d40378f2d1b1a3c94012806700f61024253807901b202dc2178475004e3a341358f1b010611142268f271e4617d41ec841f08520eea06cc35706a63c9c06c8f228143129c03c84a90c2614f203dc16500de3cb403380251e4a009c746807b1e4e036479183d91e4a01bc796802500ce01ec79380d91e460d4c05040d987fe373a03dc0271d1a11bc03d40a188ea1d2482d81c71e2e0b8c78d407b811a019c1338f2508ea009c746805d0f360a4c147826b044a0d6478d86910bea071c3ce4067804a3c9403a80131e52036c79380a11e36024c1de93f11e3203640338f11004e3a3429d807b04ca04c2050cf2500ea009c7468f2901b63c9c9c08797245e05640b78f1904be2404050807b055e45ec788416f9e4a01d40138e8d1e52036c79393810f221074012801327e2024413185f5086a3c4c03d814f11a9056606d8f271e4a3ca40ac8165a7123c620acc075004e3a349c0879125ca071c12f807b06b2061c13793c081b7036c794414b855e03c615a813c81b3004c06c83bc81b70094009809527e23c640788f248143119c0138e8d0346017478f83431e420d6415a8261265e2402012cf2501c20094149807501423c6406d80f11e5104c68cb8f2081e3099c07840db804e3a3478a80ef08c6038406d80d500ba0054009862908f2099c7958f27031e023496592c50e9a195a078c0271d1a068c21240a188361abc037807508c63cb44bd80a11e5204c40788f14826343149a5825081e3009c74680ef0d5e080c0b9814b1e460ffc22584a50a220e742c38252814301bc79680271d1a069479581f91e36431404bc1311e29020e6c68096804b118c79280271d1a01d40128f2903460f7436982c101c236343e18f1901063c9c2408f2b03f23c6c4938293012f0d1478f408388c63c9403a80271d1a009479483dd03460b0436987c31e3201bc7968413034a1212012c06f00ea118c07080db01aa3cb40138e8d00263634244862908f20a447958f27004a010401f8f231e2e0ffc2c382451042179a012c2250912009478c80831e2e0b8c78d85f50e71020e6ae8dfd010500961ab80271d1a025c1e087910f2a4b948e580a1055e04cc0128f1122da3c52050c59d218a067204bc0150026025a041c357044a36346ae81c320b61cdc0f383d325ca15cc2f38187104208fc78d407580ea3c642ca806f1e5a020c2d18f2501e20e9c0ac8f29184e14e423d828f00f202820acc0831c7e01bc796808300ea3c642d18f250b2a03c41d38f27004e3a3478d81591e460fbc070829282b317d4243847100820f8c7fe89350ae61782041c0751e3216540378f2d01060a44070826b0b463c6c79283ef1e4603c42f083cb074e0d4479381591e52309c03c860f08bd056623880271d1a068c1f18cb70f5903c603781ac810701bc796808301e20fe479240f180ea168c78c408380ea3c6414480830b463c92041c5950026020c2418f2b232e4752041c06b01c600bc1e540758b2a01bc796801304da230c04180f11e4901be0138e8d109601bc2ca80751e32072404185971e49025e78f84cd233e46f2041c26d004e3a3407d815880eb1664037c06f00ce3c440138e8d241a20e2037c84b0b7e009c746801300de01d478c85b704ce025c1de80e31e363174137808b1b763c849978083002e3c440cb82b523ee0592041c0271d1a0f947918e2f23ee311c795407580de212c2df80271d1a004c9f8846301063c947d4816f1e5211e423e90a11e4e3cac0cd934b1e2e11bc03a419b804e3a3404683df026611bc94d416f804e3a341ef884b002a36340d180751e2e4d2c0e8868914323c8c0ff80410f321bb48c2408388c609b4425801500261b5c1e383c51e52020c01c91c504060802041c0271d1a09b442580130dae3ca41f386350346461437586ed0d9e1bc42eb849f0d161504271406f9096009c746801301063c640e4826d19223c5c03780751e4a1b5c07d8f2880eb009c74683df007e118c00a801305d601d479386e30902493c79583bf23e203ce8d491bc8107009c746801304ce025c1de8f1b18ba36ec92d86e301e63c9423a808281e7009c74691d3004e3a3403a804105723c8a04bc2671096009c746801301c2118c03780831e4a1b5c794863501e6071c78d93a303863c5a041c3df1ad501be0138c5c80bf470478a402780be3cb401385971e4a166478c859500de03348c7820880df017c79680270b2a165c79285991e320fec03e891d22d1009e013852d1e51016e13585ec804f009c792805f1e5a027c78e8f0b004e3c9402f8f2d013e3c741ed863503463c542028f2303fe0b549628f2b0f5e016c8468f26804f009c02f8f2d08f63ca431a806f1e3a2d3c23f8f2708f6) (ReplayFast.packedGroup 6 0x44041f684030f26202c8fd92090b6d01ce566805b00e20c6c4dc86e080e30c6c14c806f824e35a2035c21305320c6c17f82f280d31a1426f405f8cb6196488082ab00bb0dd4810405b8d122ad2024c78f02f9009e257837d0a16130a012c1ef0555005e07f80ac802b25e418a831b1305004e00990f5045e432a009c2330456431a003c6ad030900166008c15195e32f2001c007055e001478c800304c6282a003c003000e097478e40078006001c1318f1a800f009479080051e32005c78880271d1a3c540a1800701ca005400981d906563c4c19c803f1e2e08ec2b2402584d2000a002cf1f002e3c440138e8d1e2a050c00380e5000a3c5c9d486e50d86000c1328f2104b23c741a1828f044a30d2002c00304ca3c8412c8f1d0686097c0248f1a800747dc00b8f11004e3a3490680171e2214ec0028f190326005c788800701ca009c746805d24fa000c01f845b1e2e0abc0344005802e3c440138e8d241a005c788800701ca009c746805d1b16017c78e805b0666001437186e90dd61b243ab8f1505020a1c0c59173037e181c3928509060e02244234005800e03940138e8d00e20094000800480b7016c00b8f1100d614ec002c05f1e3a005c788800701ca033c0138e8d00ba1c94965927d1b7e1b8c997800527be07f41e983b10b2a0f3c792406b802e3c4400380e5004e3a340458089017a3c6c7898dd92475017e02d80171e22001c07280271d1a3c540c5923b1e3e0abc1a1805f011602246fd405f802e3c440038f150316041479480e5019e009c746805d0e4a49f4371804127be3c8c1ee870280b7005c788800701ca009c7468f21032e3c540a1805b03963c6202dc05b004e3a3402f803f1e2e01a60e88007019a081a02fc05b002e3c447908197004e3a3402e800701ca01a400a801300be49f2034c05b002e3c4479080691e320ad443440698dfa016e00b8f111e42065c00380e50192009c7468015055e016c78c8069011602340068f1b1e4e07640358f230ed63c5c78a8143025a48e49d4406b80d2003400082af002e3c440cb800701ca009c746806b1e3a04147948f1507c6050c69a807280d701a40448f13001a0abc00b8f11004e3a3400a80131e2a0cdc8d893bc80d30abc00b8f11032e001c07280271d1a017439292cb0e4e4a5403480171e22065c00380271d1a00540098f29020a3c5478e85f1066e3c4c8d8917280d3009c04b8e8c80b7005c7888f21032e001c07280271c323a32024c23b051d001e0038025802e14ec788400f86c2473a003c05b1e5247dc0248f2500d600940038f1904b2009c74687f7002a004c0378f1b00d23c8c02083e300ce02fc371808d001e496c79381fb08fe0abc542807480d347dc0248f25004a001c78c8259004e3a343fb805d06c201a4965808d1e4e01e42ca81bd07a613aa03cc0491e4a0234793847f000e3c641f788810b323cb2034c0491e4a01a48e780271d1a017401287f7000e3c6412c80491e4a11fc79384831e56312c3a7805b1e5218e4143833300de3c6c00980790f1a3c8203cc04903523c92037c05b1e5247dc0248f25004a001c78c8259004e3a343fb805d0026022c0e38dbd18fa4b2c2ca92532642019c791836100d20e9c1e58f2701c217d409a821b06660c3c1d98f2080d3009c746805b1e524c840338f2300920fb4792406780820f8c8c2405b80923c9423d806b004e3a3401280071e321fdc009806f06b22a1478d80790b2a14e4791804100ce1e7c990932f00e2016c0a4406780d20124792847b00f216541e5835100ce3c9c009806b00de0d645428f1b0bea47dc2f5841e80f3019c79380491e4a11ec009806b00d201bc1ac8a851e3617d40038f19038e47dc0128259002a36ec39b92e5083a086c253842f0842053c8f4406f80ce3c9c04680491e4a11ec8fb806b004a001c78c82590fee004c03c8dbd00de044203cc0491e4a01a42ca90fa80df47dc01280071e3209643fb80150026052c158406980920fcc792406780923c948f680071c76012471b405b855e00540098125027901260248f2900b6128c78a405b802a004c09b8025000e3c6478880491e5209643fb801308ea04342668446809300940038f19004e376c7464007800e09d48e68f208033153c271400780d2004c0038f29114e3c9c02480191e4901260038f2900d2004c23d884b01c500660038f2900d2004c00c8f2b08fa41b407180791e35006601280150026006412e835708da02343fb80271d1a017400a801325964b14024874d01e60f02024c25d0fee009c746805d06461b8c00a80130b2a317c78b93a91e2a05cc8e040198266066409e400780d2009413c8013000e3cb442580e30092006404f8f248093009c7468f2d07ce009431f80491e4a0f1457e4049813e0092003c02500b63c94033859504ba18e402487f7004e3a348f08039000e010401f87411e463c5c3cb858703a21d5c0fa82250505012631c8467004e3a341ee87f70dc61bb492786f10091019e02d8f25004a09e40138e8d18be3c5c01f91e10dd61d5c07c405b8b5a0732012c0271d1a3c740378f2d004a019c794805b1e3209b42d680fa80eb03c4790405b80ce3ca40d18f1d004a01ac03a80131e3e01ec1de805b08c6120c23f8f171e563c9c0e1808d1aba099c91780a10eed01ee78f80671e52068c78e802500d6)) (q (ReplayFast.packedGroup 6 0x282142c14d050a1d9c75542518c2602ac128447597be17345f044738cf21a3a238c1f910cd11be17f82fd16f111b63028609196511960888afc88bb080c7bd444d9fa204da0c3c1871d25112e14a8184889307c430888a8888f183c19a44378c1240b221ac6bf069d10b625781be8853103415544258556199c88044219d823ba42a28ee684a7183c129441f8372055a20ec4af16d9106e1bd855b1c92231470d440d8cce132a202c88b0c32220a200c5fb23350ffe33382aa87fb18447d3423f8c1208fa1fbc5ef22010fd62fe8f3c87df140c83f43e985fe0c0450443c785063c3482c91748547016401e427384e60a8a198c0e106610a0e70682831e090f0630783950a2e371a1ddc11702fd05c61dd890a82d305a40b8816b1f9505a600181691eb50efe533852b14c50ef6858907b02d23fda1ddcf4f02ea05a479d4161a17a3e3c0b0900287670ecc7c68cbb16910ece5ab8cb515fd0e7e82890bf1f220584802439980ca03e2177c087011a3d220e8c0891d41072684d8f7d02d641d2032c1d100ca0e7a036c4171c9d01968618689081e0fec2d983bd081e01b4091815105c20fec344820500a246ec06383b30392032c152806507760bba140c66d0cde33f20e4c3bd03a2101405982a500a201948c182c10cd20724140436f84f62772168c68b09bd0b068c184ca850310143578d8711420a02031c35300c611d496342bf896a31da036c06d21860b441cc82a880db430c76491dd21860ef415f927500a246ec0668c5f0d12040c06780c702a210140e881e300ca01b41df83b306de11640b283c123060b0458843c1880a054402891bb0206019486180c7019a033c62f83bd24ea0afc8ee806d0d1207441df83b306de059422c80cb03c62c44160811709be055c0ae42c18d1219a4509855916120b047a98b0e86df388c1b78d96877f0f0c7ec80bb878602ec01b43bb89be055c923406d80ca01448dd80c7019a317c86183bd057e0bbc8ee868900d90bbe33182ee82cb213c0b283bb1e690ef690190c2877710ec82643b99f520aa21d9c65d0b6509c65258a55149a293c13843ad862a0c141e4439f80a20e7a1d3cb57154a09ec575439fa17608221ccc2c921850e5e2838e7e86ef34ec2928d1a85d70bac529850919b10dc62ed8e0a86b7032c06f84a88333063c0cc901686b3143c4d1435794be14342858a5486ab49040be4195834212040ca832a86a30d44670860d17590d46305860917250d163048a92867317142ad90f2865f19b4301907e86471d943b182f50ca2464212bc30b0eb5006e00d90d28377176c6d7412f861e23ca084c30b0532461c3a38d69101a205c09f818f021204bc3b28723252a4564755833b0e56022c12b81690e7a03d46ee852103750c362798eaa85e71684187831b14190bbe08c8e0285d7141c2878a7885c706dc7db42d59f9a415c80b42d3a26618e488742c19612180c58742bd982217f460d42b5856a27542fe89da85733f84848813f20550ad630185fb13a50ace4d3860313550ac615e83288547196c330866703bd045608a8162851312d429584ce850f0c6c8ff41f98c1207e2142c4ff11b904362e4810c85070f6c77f428180a205b213ec5171ead09de92b842c84eb021c5f642718cde396a137c2a31fa909b633d8f7484d71824797426588ea09f2131c5070f09098627f8d6484bf0d841b584ca84bb32742928ca684b7015c1b18449074109560cf8a8484a70e3422b411d8ab6170c08e4241a70a15fa11fc50706fa449a11ec4ab240d08ee7db93870f2508be28388ec84571c341f442298616083a113c5730bbd086e292831b25dd0856093821483b34ca48c5411d83b24792025c4af0cee14148fc8e83101a202c40a87b50f761c6441391e509a212dc2a4804b031604fc08e80f70e120c3210cc5dd107d085e85e86972131085618d829920c9083e14c8d76840319bc3de418383061a320fec503029a3af20fdc1af1f6d07e62858e70813f19bc04f41e78236358a0f2c69f0c820d3a0edc3070c0e18ca0ecc8c50af10736286811b0dba209a0e1c1af23164e1c7db4045838608cc02281e4839719b43378c9a839315bc11141c783e226ea0e2c26f0522032c41641c185c212ca0dfc299100d06f6233849a835b0c3c6c087930dc2205c2a18fba83530c3c9b041a58a3206120d1c6bd1ebd06761c691048337066c4fd82fd13f1066e18182ff143d064e183830116ed061e77e84371df50596427904282b305640b28b0882e70db48e7416f806200d41cf839907450596647815906ee2bda0accaed191d053e14d8d971eb1052e3ba81f100d1052614f8418827b0db41e6413583e204ce3578e8f10320aaa098c4010d3104b67e18fd90cd1049637a8bce822304442e085c915ed044657c85cf168904362e28b48800b00146a4810d0ba2172c6a3410d9a92353c2b98d491aa503ee018801d03e903e6028880081e70c0417840f19262163a072c6671d75038e1cb8de281b7159c2ed8eac81b31ab423040c9835e23ca05fc64b0a1a1ef205ec6051d69027e286809e816f09ec89140a18a1a290a04fc11b0f79025e28f8baa8027004c7bb8f61044e3dba041c4a1237101ee68385251a5101e679b8d2c80eb084c1d890f880e7184c25340698c22164202dc06900b61a140398c4305320c6c27186710cb2) (q (ReplayFast.packedGroup 6 0x1d262fc82ed19bd1d1e33989f5163e143417885b916911d1642585bf0e811d0e33586330d36462c17886791561036e0f980da8e833ea41e184ec8dc7142c49f4271949e09c42878503197d186e30d8a5b0a16294230dc50d0a1e330a138c6a1149e186c13846d78dc61b5a39fc5fb20ed1cf618084e88e7711dc55e46d39a161b4a39cc6770cf22fea36bccc50a1e297220bc1af075907264dc81c9228624fc4a18417129118a668286288c5718ac18182fd16e118b636b862c8e0719d4381407b80f6148c688473787ee0aa4396c391070613b2395c72b17ca142c5f7472b8a0e14145f1472789da0aa2389c71306060bf45ac4713976e0bfc5ad4397872e2c1c28489e68e1b0c544184709853a0aaa382c02101591b8674b8a768d8f293c36345d18dc2455458b458f8ba2163a381c6770cf22fe2375c0e1040d175e0f684a28ba3174412e45d38c260bb22e8c5d30dd611dc2df85d10bae2af45a98b0f12d22cb42788b388dfb073c2ab45d78ace175a2e8c5d30ba22d2237dc7cf0e863be41f08f008ddb0b9c27946eb8d161382374c6e905fa0c0c5ba46e9970e0bfc61746e796c20bfc5e346e593ea0c1c55146e38a1a142c52946e18a1a14144f646dd967e2b4c4f9823b166d1b6618082ff13b91b5e17e830316dd1b5610988ca8da30b04364c51109c518c62c186308c7b164c2e3861c8c7701540c245ff8ace16d22e5c30305fa2a322c9c5930b95139627285c720e62d4a272c4e51aa217fc67245d7872a37122c9c5fb0c0e2eba2bac9db0c0225da272c5fb0c0a338a23bc4e508ee15d426a858e8aeb15d423b884b0b261a9c14d8a13097612f4255863c8b2715d42b38689109616fc04d8f410b16164c2da83950406175c31d447788ee195a361c9f50b8e27c223bc6d1053615d434586a70d5e138442585bf0d92080c1558e0b2106448430781f3017605fc0cd85f90daa1b0c33982f108ee401a36ac66b15462c7c5968b0f0a16127c31982ff15a91b462ba85bf0da22c4c58a852b096a1c541d48e0a8da315d436885bf1cae159c2c583751de23784591904516091b4e6f084c30a16334a368c5750b7e159c2c583750da6174c5778af30da22bc2369cb39163e2cb4368c4ff20811b3e58d85c7163d1b3630c859e8d93159c7bd46c79602143c4f446c395b62b7479f8ade89cb139432b46918b7e03c232bc59f0c32171c5a646498c82171c59e8505163519065a08505163d187630e8aa28b9735443008bb08b1f163c3458e088b1f174c2e58b4e89cb15d42df86890ace1904168838f0b1e19242ba85bf0ace1a242da86410aea0b441c784e50b7e10441e185670b1e026c353884b040607cc2f6464b85fe2a3a324c3990b690196032858e8baf10ac2eb46418d16138a31ec5670d12212c2df858d199e1a9c1cd83891d3217b231dc567073617b2272c5bf0aea1a2c27283f31c1513962b385bf094a37141ca84e484ef09dc00543f187e20e646bc4637928e06bc0d989ca8c63131c334459381f23ffc2c9462d97020bfc614462b97060bfc61545d58c12417a0cdc19b0baa0c041838b648c533a1469342db8bd60b6a30dc50114b117c626a853484ef035c13b435f9cbe0d7a2f6c4a30a41019603284108bd70a6c16282a88baf002c16180c28bab0c140cd447b88f605ca2bad0830ae916e62fe8b528aeb16ac2e6868b076616e42ba85c589aa2c7a2bac5ab0b9a2ba4596867315aa17348c5880d0f6a2ce417e84ff0aea37822e1c52b1b4d16e62d585cd165a420c2dc404b8a4a012a2dcc5ab0b9a2d044b48ae9231606dc40a87190ffa2ce22d0cad5036a2a8a04fc4af013d07360e685a08b57165c5a445a189aa2c622cbc619168d11de17e830f08ed14ce10185b888ef1e4c40b87230c6e0cea1a0c63b0c7a0d020ecc1b303b10c8e1828f5484bb2bf430c8afa84770c0418d901d0a460534191882e836b0bfc73d418f84ba148c2958c9e821319e40388857047604240c784770c5a06d49b685328acb146c0c0455b824e41922a7c5231b391536093852b0db111d623a8afe89d30534281884888eb0ecc5558ac308ea13a44d08071194913a633c854d0c061a34347880d0eca0c6c6dc8619269e13a4654454d97b626740388ca088eb11d42a68ac315fa0c6c2e68db90c3232a42958ca28a9b32cc30c8cb088eb13845ed88bd177211d42a6867305fe14645ae854506ea2f5c5ee454d97720c0450740a18142153451f447988f22e24659454d8a1a140c64c41558f4215345e5403f807e05522a6c7a10636307a2a3c5090d1d15162658429097a12ec0f781e9006d126e510849b183d12167cb852888db11b42428c94830f061c6da843108763a5229dc30b036e3584107453989fa20aa29bd35302fd11be2378c1f06062d9a202c90702fd0b0620282c08177101405d4255880a095209ac4050269052e202814a82df10140b7452f880a380a099c405026504b6202812c829f10140a74529880a2862293c4050ed514862028bd889e7101474f44ed880a3f0a267c4051d1d13362028fae897310147de44b7880a218a255c405234500de2028036894710148c141d98a3e076224fc6770c3512761be8a3c89370bf41808a2e890b18242fe8c968903142c1be823f0c92192c44b8df088ff07e471e447d86ea36a42a644798c1617f45c540a189fe) (ReplayFast.packedGroup 6 0x461c40591fb101a1d9433c85fd07ea11cc26083b91b822b1a3acc5091fad0afe08d8a868193016c33c868d102e1c8c40986db057e016c4ed80c9150d1cee39d8a7c8dab315c23f8c3688fb11f462b430b8daa0c2c47e8ba48eaf25cc6e089868eab17f46c2855d17ae08460f1837504211b8e28686e28ea7180489c4745860a397239bca39036e29e20a5c871029601a433280248cf71d144e489911909038e33380e28a770bf429d42898cf60a220b7c02d02dd10b621685699b0615a2321cd830e6d11762b7845c89e71aa40c242ef81120bba140c66b050109f625d827c817f190c05f416f803e05ba09ac8f70269052e47b814a857b13cc1564251857a180c2fd8c0e842309441088f988e8b28cc4a281b714e51d0e81384188e271c4c18382ff14511c4e5b983011409133e49d830712d911f617e86a10d3e016c6288743131212043fd81b708fa30da216cd83099d0fd63a2868d101647ec4068713033619ac5eb8d850aba0dd40f184250ea610b417f8c2307ea3092216c66b07722df42168b648ea7066c3a28bd706ea36140f184250aba1a3440591fb101a1c4c335830305fa0ee45b583f5895e41541fa47518e9a2e1417f8c2c8e9b0c0c17e8b728e8f1d1c5c28307146d1d1e181830514091d1633b86791cc20bf45df4743987a0bf463c473f8e7e30b41808a368e7f0c1417e8a288e77016c528847f14b51ce60d78dec8e5b050c4dc472ba2d645dc1ec8f0e8ddb456c77b83d922a51b9e332865b0b7918be0128cdc80bb01741fb44c18cd615745eb84c10c5d0dde1bb8bf28dc328ac5438a1b00d6281a064c31501911b665d38d41181601ac62946d39b061b3e212872d05551b2e67b850914b5195e0f18e810afd0afe02d8315057e460450280c912e9192e27e850914d1163e333827d01c5134e50a850317fd127e519850318fd038e07184ec87732dec5b48b95045225ba1b9c31b041d0afe31c86ca84c3049c82e8d76833b0afc63a40659d2e1b842878cd680b70ee402d86110b7e07c42c686650fdd016e32b858f07720dcc2df86cf0e9a1b3c325858f0772036c3a284d300b607b4155405b8b7e11dc2c783b9033a1b9c33c91f910161eec40687630f6a395c2b3884b093e1b4c1ba88a100ca1abc01b817f0776051c02d8f3704c2215c627449f893e33d2367c64b0dca0672325c19d08ee1924325869105fe01c454b46918c322b4a325c94f05fe254a324caa705fe2a2a032ce570ace1d1c03245cb8c3227ca2e2c6d913c20c1c54644d381b6212c1c7809b0d22112635781ed05810dce1dc84770b7e1a2c173844909a60672032c3c300ca0dca269c5cb0c962b0224fc9b519f23adc67643bb8d5e1a9c1dd86688773134c34590db0e76127c1dc86bf08ee19cc2c785bf12d2171428a84d5163e47e440587bb165a049c2578e1309a20ea428e815702fe3ea481c8151120e0aac25084150372206a2e2c96913ea2cb48c5880d0f6a08c42e243b98d16134c23b90db0e76127c339858f0b7e13541738969163e47e440587bb165a049c70983a90771127e24f873b093e1b3a272c4e5144e0c1c5b744e585fe0c045014335866a289c1828c28893f127c4b48b41230e202c3dd8b2d1d6e2ce224fc5cd1676258c8c3880b0f762c9c75b8b32837f12bc0df880c866b0bf41808a32833b11dc19a819d0b8e2ae423b858f033a0cd432485c709ca127c26a8e57155e2ab42858742893f11dc19a819d0b8e2ae423b86ed066a19242c78e570e5606742e384e50cd618cc24f8ab080cb159c76880650b6d1bb6324858f071e06742e384e5066a11dc425866b0ad22ad44ef8ab912a206c472b8b3515591b3e2e68477156d1b0e30c89d2866b0cd4324c19d09a717342cb43358c92163c19a838f1cae06742e384e509a6212c2b4839708ee1d0a324c58f066a395c2698cc10b1e06742e384e511610cd60ce85c70b1e13942698b3d0cf2212c19a82f1071e14242b486c289cb17ec5a68e570e7d134e272858f09aa06742c788b10cae395c26985b98c322c72269c50b0c322c321bbcd03173201ac61f419d88ee1ce42dc8377033a14642c7884b09a6337c5d485d787161512269c4d316820bc427e8b388b73212c1bb819d0b1e0e3c2b4c425220207cc2eb44d38b7206721c6c92f0bd224b20cec377033a2c7c39d8679071a2d0428284d305e220cc5d4438d871a2cb2269c73b0cf2337c4498b0e871b25a439d858f06ee461c40587bb0cf21a2c86d84770b7e12bc09384d109a614741d48fa9071a128481c8e78871b337c79f8b0e848718ec07ec24301f90676339858f033a395c27282f1161e142c58f419d8d9e1cec33c84e5033a0cd632482f0833b1cec33c858f08ee212c2df868b09ca0bc42858b0f071a37140ce860f0cba15a419a86ec8e9b036c8908e570e991d3e08b874709551d360ab80b101fe032c067853f20711d1e1b591888c7b0e346e285130c1e1974358437786ee18f42c7838f0d2207b40f9884b09461d1c23b873909ca0bc23a3c4fb099518f61bb84e50b1e19cc31e86c31cae1b5c178463d8ce60ddc272863d212e1b3a31ec37709ca163c72b86d71b0113962c785bf0e8e139431e81f103391d1e72b9121171d0dde4b489f50e8e0ddc2dcc4d50b1d0dde39d8679168214248c382f1102a16e438c8377240d07f625a852b03f9))))) (q (q (q (ReplayFast.packedGroup 6 0x3c242fa8ed680470b7c011456b92d62cbc55f856b024e412a2b5cb2f07622d422aac5110b0a132c32f853c850b0a9c03a82848983132c12f86590cc60f348e785b501c238a21c3c4830aad0cc68b885f522150c9607c8fff08510a1630c8b5684e7194c13983e707c23b8a139ceeb07c644f20eecd1d0a5634c2071c38701c5069e16f8023099901e607c82ac80eb135c03a84d705ca32e441f85d90d7a0cc406185790c3232b44d08a49194a32cc61981b10a4a19b4180908680eb18640d18b2d05ca01d441f83310186420c17286850d7a069c142856b069e0774275817304e6155479b807880eb0b9403a81350bc20b6e38087a880eb0b6c172807485b70b947f5829b0d0e0c9462f82da80eb489c3a18285079e01d4260894b139e262c11d89c48ad7199415444c180ea049c80f902f0762130203acbc7182e01d45b044c1a56e2ec2153c2a709c1112655f8127165d0d762e48b50854f186415341c58d7e0712153cb2d13ea2c7c4b482310f6647ec0d1830921060a9c4b44331a3ba0ab2153cad5041e2af203ccd150a5601e20eec5bd03ba4d2c33382a6850b038498441a7834e0cc41ae41f995ce07e42b54251871e176c06d809b0892333a10dc301050907e65aa84d909b6420c0fc89db1a822a1c60d8d231a0614946ba41f985ca08640fc82018c3e2a0a0fcc2e504321af426d84d92106086c10081f90389086e30f8d3e84032c74841825103462c7433784c121060c243968201023626f44bf89890cfe086a396c9d902361cb2128c603056a094468c8d051ae908061008ad28e5b208c68f4201840212bc59542018a1a0c04100421b8602086a2b5cae701822d520f2c1350bcd03065a982e50182079441f8cb683cb16fc8418a4703ca32ac4cf81b105ca328c3a18bdd024e15aa060d08305ca1af406086990e03196c1544653a2923b9c1f2913a8af31d2409a8652884327cc1808ad281830b9435e85790e861c0421082510c061d2415a80c11a31108638081e5084229dc62883010e8910862df82e50d7a1d0c0f28495069e0d2c6fa882d034e0d6c2108217228e1cb481847459a7229dc6288d130cda07f4695470185ca1af42bc81350389194e2fc82ed171d15e60f284dc86f719bc329870106f615e4326880883cb07945a941c5869e07141a541e583ca1ce630f8b4c83cb135c58e82e5107e176439c8cdf168e0b9441f85d909ae1ce41ce861b21061d0c35e85bf1cee1fec3ff834f1bea3b8c6d689bd133e26a4257849103ca202239cc51305ca20fc84186bd069e0d2c6fa80c3236a07120f5ccf50a06297207fc7e711ca0e5428b860f20122e4402a82c103d602b406780ff1c4647aa365c9eb09fe27a2316c9ed0a062cc22f9ca170a5e148205fc0bf0d1d130636585050a1a29da049c093011e35ba239c50d08e508462ae8bd7042236c2138c69d04e111f6804842907361332189cd270a0629ca095c31302560aea239c4ff146107e60f888f71afa0a9c1c2839309d9067663d819c838f07a42664135826a23dc0f8814b0fde40241cd84ec81c7038c15440c9872a15a2041c305060624e2033c1f1071e052a02ec0671576019c4b3806700ba020c3a380c908e5020e033805d0106016c33c868d102e1c8c39c89f2810701740338c2d0d16020c0e38c8c8107016c33c868d101a28dc3358c930c060fbc640405d80ce11cc02e874d00b619e434688170e462a845a98ad304f63f0202ec68b038e019c041805d163a07e41dccb470c062d4a0fcc67900b61a3c27f8b3680bb019c02d86790d1a20343ee868b05ce360c1dc8cdf00b9020e033847300b619e4346880d0fba1a2c173869f00ba07e45a38067163a02ac30982fd0d421a7c40a8719101a016c3fd88a506ea0974041847c83f31a2c173806700b619e4346880d0fba1a7c02e8b4700b6019c33c868d03f2203202ec05b00ba2d1a0fccb1d03f22c32239c06715cd0a8e18582a28773163c73c405d80ba0ab2033cf87253a186403342bd83622dfa033cae9057a019c02d86790d1a205c39189f5154606bc42f433f835e1cda15ec61912d2186415e41ab83560cfa15ec2bd0772019c58f8aa30c3a2eec201c4ff1671019e033868b038d0af602d806707722ba434582e710ea0af4019868b05ce106456f812709c240cc2ed861715c90fd607c89ba8773019c34582e706170fdc6c183890579019e185806709822b8c30c874514fd0c2e02d86790d1a20343ee8db103c6042634589ba80cf0c2c260861907720c2c1fa80670a82016c33c868d101a1fb41c68cfb1256100c0848c5888070bf462c43b980b619e4346880d0fba1a2c173847300ce145434582e700b60ee2185c05b0cf21a3440687dd1b62078c34582e70559019e345805b05ce0c2c8a0909d0bce177c207840908060fe42ca8ec12132424c84a80670be607fa185c05b0cf21a3440687dd0d160b9c185847289831b0c4ea4473855a078c6d8896286171a2c02d830b05ce14641dcc2ad0c8603e420285e71dd640cc0a08fe486170fd4345805b0cf21a3440687dd08e60c2c6d881e31ece0a5c1dc44738cf211cc59d81b71f5a2b3a239c68d101a1fb42fe875519820bc417e8ac708fe2b121fac68b00b619e4173868d101a1f745718db103c60ab2185c05b0cf21a3440687650c5a1d5c1858ace85470ab415183f68773) (ReplayFast.packedGroup 6 0x427a1a7c34f176a180c5d641a7888a25320a1c143034e3aa22a6cef7214e05147f844ed831e1302273c4e70dd9127651f849d1489139e2738eed07be452a273c3e507ae3bba267c60b0c062e9a260cfef214a41e43a58ef486930d24301897289530f941f3914e894f061405880cb065512566808cfe87ef1ba43a886170c550fa61fb83e922960f848ab43f7a2b60fdc8af448f9f06457c21d9152824b049418d86f5184911f644e83e71b363c0a1eecef722be0f748ad4475979a0c3c18a8bbc88bf22dc10988da83c331240f08b9e88ab19b433789b0889706c40d78c8a889315dc33d444593a206cc4ca43f787aa454a1f4c3db07ae453a1dec27b21cd0e961f18ef685670acc302860913a9020e04184ce873718dc4c9435d935e143427f894286ab0d244bb434f8c0e182c6a743498c0e182c4ea432581f20aaa125d2170699077e0ef824a83cb179c0f2419387d2064c51642db950234c462d873d18250b562c385e28517108c0c490cf03ee10ca0c4c189031604e49a98414850711540c242618a26155a12fc7ef03e2199488c41f9a17a0f7485b414385aa05140a18fa483cb0ecc03f41c983ca3ae20b5c35d16ad038e0e480e31b8604fc0fc41339b56368c1ec8f45000604cc0b58fb281c70504071813284870f8c1ee911e83f3367c75341359ffa3fd47f941339f8a0f647e340e3828a050c7ce83d91f3d03262fe85fb1691030601983a2809f04cc23e40238046123c24a8b0e80472d042488b068013008c00488010102013c00e8101000e0d541a640238012008c17280c90a36038c06084dc81c7360c07183f68193002401182e5019210d428a82ad0486055a064c0090046137428c86bd05ca0aa433086b107ee1724225834e8047002401184e30a2a030621a87e524064d6c0bf40238012138406080c90012138401180c10b1e0aac271851902ae0b7c2f383b300fe3ac422a845309820a2a060c00909c2138c0ab86bf0a32008c0fc8569026a11f40f987a7018107e600484e10a32138c0bf81570d7e008c16f85e7076601fc75885f903f2015c1d2881104be06e47a8425f89c2146412f83750766179c48382ab04ba0ef42b5867306921a320fcc519084a151431d881b01831bf405840758a32146c1ce4009818201d417280090d920c920d3d0571d710066224896a801309740608019034e07b400488110a2e01d417285e7076601fc26382db03aa17e40fc40098182069c03a82df05ca00640f685e709c6144426083b309964624141807f0a7a17e40f48031083215ac381868d101a002413c8b9b04c1069e03a8019006a007c0d343318c322a8200cc01904b90a164d089970926266a00cc0c1073601d4011801900b2128c264828505ca0cc41d9807f05b617e415281f50c2618bc0fcc67103f21a3440687dd0cae16aa1f7cc5913aa30440388d1a8737030403a82df10e2106400c828505ca0cc41d9807f06ea0b6c15583bd1f260e6a1dec6650cb63ea42da86eb06210e6e2b5839b0e061a321cdc5f9069320343ee83490b7622d45a64349968a2d2430b8b4686630cc402d81f886630064060807507120e6c0d38589050a01fc16dc07505ca030427184c90a790a1617285e70736161c1c481a684c309844fa42658d9a1ce42cf42618cd62ce41f78ad483cb413c1f19046803301d417280190182138c2888428823f0c6c14c854c808b01146ae401983ca01d417280c100461b440f9801d03de047c004c0c100ea0b942718511076601fc29e861505be1304265918920fa01d416f80c105ca138c28884c10996462470f807f0a7a17e435f8419078e07e422280190ce61a34395834d1016066418491e323f61eec9208265050a1d1c389800909ce34246998c0307620982142c3310af109968b39165224a43bc1329106823f01d413c82df0182079417284e30a22130401186d103e60ecc03f853d0bf207bc02a801d08ea058c14181f90ce61a345cd880d0eca1b841de8dab07b2047c75441f986660a140fc41e580ea0b9406085e70aaa138a03ac07900e9071625383c6829f12a44e78491134901d60a7807503ca3fac0e241c99a96194c0e441e58182053c03a81e500b2144484182a9014a198427680e30a7a0e2430a428b878e09720f2c0c100ea144422f41c99b663aca0a7c14f055901d6271868b01820ccc03a81f8829f03040e4814f03e2178426b800500fe207c1228434839307c40a785e105b6138a0a7c0c103920a2c0f781e9012a1c9c01984a309ae1afc0f881e5076601fc0a7834920010a2e0e4828b03d213ac84182a90b3a1b9a254c48f092a26aa22fc5ef099507260e4843503920a2e1a784e2839307c40608245039220fc1d9807f103e138a0e4c24503e203042f381c909920aa4330882083934b640608245051607c42f384d708be420c15481150e8614d422c8d950391117e25284a90a2e117c06a80e281e7181c079434f85ca1af41a7474d8b3a29b41a641bf837e2a842b18a9e837f2a9454b8a8d15162a543358703037e1a32198c3e506611b7636e8aba8e271c4c7eb42a793b6181c4ba40c1854e03042704747937a14ac4e1426b9366274c4e1826b13511d167a583a286934d2c90a83488e5b1714347433187b20cc2380c36d238a05ca37dced907aa3b6a1e3c6fb078d194e1f183d92091172602c82ac8af3)) (q (ReplayFast.packedGroup 6 0x1962b982f503c6079c11780651cc908be2b98cde80cb0bd40f18e4300c901be02d82f503c6079c339880f1bde2054326864f0aba1c644f9806f05d638b41178525036226f2037c80f10161eec3398c09139a344c03781270d6e13421a1c52514c1079e1a1830d00ba002426a834305ea078c66f8673233219342ae8cc314a2079c4d4434380ba016c1a186790012182417a81e31bde1a342ae880d0fba15fc1be83451cca135452d830118790d1626a861a8687002417a81e30c1219cc4078def101a15743ee857f09aa0df45f842f59bca0bd2186c5cd161d0bd6038805c852f1b8c1ac8940838f007c0e3423f847e002205dc0910175079e28681e6835b0bf40d6429581ee188211fc6bf0c7908f620383f083bb0ccc31b41d18bd61f820b2c5cf083504760c881d080c703dc03140a79a82348c3778d36814b2b4c30c8ad480e3016c004816503ba1b4c0388619047901c60b281dd00e2002436982da80e300243698019101e20343ee8feb014a22d430c8e11014e44b45f58c3900e2332a053cc3f17e60e4418d86ca814b002436986730032185c28a86bf101e20343b28feb014a0aac0ab817f0cc20a5c14e80a7028e3ac43a68295219e0c246dc82f50a3a1a8481c8e3b0239077600c816519be3fac11f81dd0c32006466f823f00ca10847eb42eb9a822a1c4ed8bb31a450b6e59f8b0d09022c7211fc00909aa006466f823f101e203433986190c361cec1978616847f203c40687dd0cd61b5c11f82db10fe31848968c3e85b72a1c8968a5c847b19cc58f847f161d0776407880b231a203433582eb1fae1b2411e907f14360774537423d989e148c11e42918ce6313c61f8a2b1c9a262a11fca5320fe30e20b2cfeb00320fbc30c8c0f13a6315c0388d1881bb142c1be8c3108fd02967f5805b0012037405286cf05b5037606e830d19820064339816505220bfc11f430d81ba330400c8a9d02ca0bfc5674291952611c454a40dd814a037416d421386fa15fa06ec51501ba0aaa0fec0e10ec1078600583430185077618d901c829704940aa83b1178504262878440803300640a5801911ee078408441bf881240e206dc61f161500666f281dd0032017400480db055500663458019085a016c0df8feb03fa24c42b841fd892a07f45c783f71fad07f62858b0d0c322c3a0dfc68b126215c40fe8019085a016c2c886af037e0aaa06ec29f02fe289492080dd01960a4486741bf8d16203c406876505020a5c5c781bf02fe051c2b182ff1fae0be42858213161901ae5598b37153201ac56541fd9bca07f2140caaf152a2b1c0358b1c83fb077402e81e180120e4c1c284cc803300647f5810880330774345805b00321f9c02e80091cae15c432e84470b8a17447eb861d0c3e164a0eec0a500b90596339880f0d1e20342068e7b0689009e5c78fd680330b6c0fe80190556064c140835106ae1ad438881dd052e064c140835106ae1ad438886a30dbe3d94186865306360aec0b289ad004e07820eeca2d18823124118898c803307f416d8019001213541a8819303ba19b430a41dd99b61ad438c81dd145a26346248bb318a9006616d82ab053e2aa4194841905ce00620fec2db06e60d5c0c982ab03fa002406d840086e70b6c155837303f9103654e860d16110b6e20682db081a163402e440d855601742ba83738cca0a7c14e8009096e1644357840c861b26dc677837317e90b6e3638b8d0b8a36020fec32905ce0a3c1d38aa9221d077628081dd150229c450e8a6514aa19b418d8e6283bb3d940ee866d0d4a47ec16d8bfd03fa301216dc299063613a431782ba83bb0b6c6098d3103ba191c18d814d0619163600485c5171a360426a8396803300648154575971e19cc02d86c70e5908ee5328c4904762ff2153c5750bf60a9a253c0fb077305fc0c28055094d07561b381d4830719dc0c140c981920ee22b8c60f0ae21632009c013129d15c672285e483ab07542b8439199da049c5f943839b0615141c88383038e00da07ec05501f91b3607d88708c631354004430b885a0c2c2b482a50c6108fe5638acd047e2b1211ecc53145608f44c546cb8cf20a646b345018d9629c42808a548d97143c2818cd48cff19fc52b84b514b11b26629830114f1036e06d85db0e811a065508b3f227227ca329cbfd143a08c44c0411d963a2d1c5868b4d16560df4304811c8c2f016c36a8c3c8ac72b54569861715a110063298b5516a22afc56b8b2f16422d5c2b18299095e19bc200467f896212bc5304671804a1c9a12bc1b304ad07661898bd3180e28545ff81d917ed194e3298bfd0cfe3062329c6810d063482325c5112011185630a8d3118b6053454045c98d96140c2868b148627192c18944cf899e1722121cedf04861bea317cd0d024e271a315cf4521be000a30acd3d1a6234744eb87c518250a166668fbf1d7e0504807414f829e0a121aac1b706a917be23b8fd68403186410041eb83d6143427f8a6e8897112c2868503172d172669d86071749112e4fe84ff13fd0d560d78a0086930d241aa420f8896083c0db8a7a8b773b0c0a090128b573fec754420f932a112c51d41878a1639d20b2cc5b13ae304c1078d1c826b04d40c3814102c9167686b8ef3207600fc85143e39dee454c1f1915e8af33fc42b5d03f027e429a2aac143002911167f38eed028a) (q (ReplayFast.packedGroup 6 0xeb2009c01700120b9c2f08013021a008c02c8075017a1d1203ac2a503d21a543498fb50909008e0098017021a0024173808305560a7c20c85e11ffe3e4c155820100ea1a54358813d09ba163c01184a51e1a413c2d5814101ba258a09ec07509ae0a0c1ce408380120b9c155829f0832020c419839d09ae095a041c28f0106255a086c013002e178400482e7021a03e4152907d0d2604f41e3816502bb3e9c0ae824902ad059626e84a506b6079a0aecfa702ae114c40d41118a321512086c5e100120b9c21280af20fa137435d82ab053e106408688d121f622b2060c0e100e502be0a880810556032c7ca40839522178457e8aab15b22bc4088827b1e65004e00b800905ce004c0578059054a020c3498234810702bc152801300b2005c2f0800905ce03040f484a30105030600482e700b202f60fa81d70d2a1a4c2638130815f005c83e820100263ffc2f080af018210640a180bc829f1aec8ca40c1803a030205ec95b06ba25744b2896302ca25a2057c2010bc2002417384d7055621c42c78419094a050c0a79141042d020e34981d48027005c2f0800905ce1a5434980bd09ba004c07c82a5027a02bc1e3808308324c4c07d91952191020e26e80f90bc20f1c2a985f9040200240a18083232a0a5c49b895b12aa258c182837a810717e410080090106256c4b1835d06f502be07c84dd00120b9c34a815d120e3a7420c9313264e055400e80fb019646540578d5b0982290c2958a4082bb03e44ab85e108ca050a009c009002e1784009852d02a202046f98801019a032c00e832702ba05a40aa82f28027005c05e84dd00120b9c349869520fa004c2f08009232a0aac333829f083204341e783cd01c2033c0108293015e077a086c32909ce0d640868bc2802700242f0828f04020024155829f08320d641e783cd01c2033c010821f028602b400943598652155427342f39ab62792106c159088908060868111169d02f600482e70d261a5400b85e109ae02f407c82a5027a41f41e384a506b60bb492384530266080205ec00905ce135c00b85e1065202f42968151010237cc40080cd01960074106815d06b205a61f4816905e50d661948535031e055485290eb1ab6251a05ec00905ce135c00b85e1017a0aac2c780ff894a036e8a080231b223b2a05ec3290a6a063c0aa80bd21b245442249160817b42bc8408ecd1aae42fa00bc00905ce005c34b86950d26097c6ea830b20fa12541fb859f02be12bc05e80da802f0024173869704be005c00482e70d2e03fc0048375092a0d642cf84af02bd03fe7c98fff0012135c1ca80ff2282095c0118d8e86b312540cd824b0b3e202428685ca82bf1864595401780120b9c03480170ad21a5c34a869309ba03c46ea8fa70a2a0a942c083bb0771005e00482e70d2e1a54349835901e20a9409e80f103e601a4004907d078e005c07f84dd0aa60d5c2c090c90262057c194813305e6139a07fc4d701fe12921abc60f2325095e1ab8956829b266449e8257029a2612034c7ef03e21994034435186a2255a1acc0f91ffe03c21abcaf515562b64561853b15e1095e4be899b131e261412b893c86a325544ae895312be25a44ac895b05fa12d405e4345879e0f3406790e28687117c49943398bbe436c03f43318bb21a62190ca9d04f62d2218fc969129e09ec4aa40bd8a1602f20b4c62b1b560f540b4906302d2357c7dc42eb8a460d0a100c2010b3d05860b0904e85b72d5c30c8b54852311f47e4426ba40e2a22125c61d0c0e17ec550422b8cda17520adc6030c162a8a06ec96112ba25944ab80dd12b103f6481842a81bb0de411583388123015400b408f811e02442b240b18cc23ed2053c05d00d7016c148807100d615cc66f863103c6203c720880d101615743da87bb0ae609ac05380dd17d233241368cd0814f2fc4675826d19e501ae148807100d607bc0f481e30012018c05886431b0614641c182a509460b040ad83750ce64c4c5eb8be70232051c05340b1852201c40f1880f101a1f746d882da80d70a44038806300d6145431d86bf02ae02c407e824a85231a2c0318291061a002417584de861b02ac35f84f323290bae28d8d830bad0a46031800900d6128481c851d1b720296052831b036b2af430c8aba80d7018c407880b0f7620343b287dd001206d436981e31b6201aa140c5bd07f216d2035cb2b00d62cfc4b38eb7157506d6407880d0eca06d41bb86d90a0a16820dac80f101a1d94140880d066208bc0da8690845f141430c8b3e83cf146c0bf8d2f1bc5028e331920080c7017402d80630ce6203c40687dd014636c45eb81e306ea079c0f5c5170851079e051861903ce203c40685fd0cda07ac83f829083cf079c051c063045e27cc36e8009101e203433986bf232a028c26a82eb029a26247268c3c85d734dc6268cf30a1a0cba117c2eb045e4d12175caa1045f002411785731752203c406866d060e44e47aa82eb0c322c7c26a8b4085d7203c4068573175219b4340822f0ae62ea400484d5101e20341838f55163908be4f981e78c3227d2037c62d0a123a22032c06509fa140c5004065974214244ff40638ae601bc186805d05ea078c032869f0fbe1a842b9800907a601bc0f38673101e466440688150c9a15743ee871911ea335c5f4857f199220c4292831f064215242a580630e29) (ReplayFast.packedGroup 6 0x1441cc82ab1f523882028d0e51ec643748748fd321da05d431f843b14a5011e00b804d05ce00241fd840f0a5a00541a68151000e0f4c023857900a23e6c798903b204a18fc0ba89f480a304fc0c580031fda3fa47ed80e908ce43fa023c123120e356c4ef89f713c20a646b44015802e013417380b3055604048dd80531ae2002420783fb01e23ea4860813f21b6103c00a903e802f05447bc80e90a5a2f44899912f008e10ec15c8fe1013a1bcc37c92c50f121bc400b80811002032c00e8136802f0f4c20783fb226e44c41a98016809b0334026810302a204041a380cb057204dc00e810f100205f426d82d30179013606681511ef2014486680812376014c8978fe10a5a35cc1fd9133226e44c41a9804c80a303340a880b300a20e6407c91bb07a6040c08684db23a244cc8878f7921c244d431f808700c1043606691dd226d0336066810d01f217741cc83fb0b6d018603082590529043617080cd021a16fc5e88ccf0a5a005407f81350aee053426d8df307d22bda0a6c01501fe04345e881350aee03342df8ccf034619ec05782ab07f63ea209ad035027e3f9a086c697021904c60018fdb008a3f3a086c57905c20052066c151019a1a5c5e882e1002a045405783fb026a068c0be82ab0af203c47108a250342043409881b71d3504d60668697022a0b8400a8051073246ec082857923a204c42cc807a82633fbc09f903c815f03e4057401783fe0dfc2e08016822b05440ab410d967a28d459d41059fa604fc80d40cd820a054434b86930a5a2f4426d808110020d1406680cb003e00741f48209026e004c16e913f05e504160d1914c81ff3f3c09f901881bb251c0ee81b1190d02f639b81b10179036e11e88a0817b0cfc64440b1820a0f5c1f28ec6813f078c4dd40838cde39aa03ac38f0ad1015e21d91af03fd008e02a81b903e9005e1ea81bc802b1064989801d019646ea009c00905ce004c00a865d0652002c27586971ca1005600482e700261a1400a8d89002e0c2c2b385d900460a9404f86690d5a1d3c0bf40238bb205ba00bc00905ce00546c48013002e1a5c01186971b121a1402b805900ea07d40b681d70b69015e88086630d2a027a011c2ab084a21c414e8fa906c200dc02b81a4802f1374004832905ce004c3428023054a2f1400b80f9002a1aec28a809f02ba1014041885b0141020e33185150d0a020c0a7863b1009020e00481550652020a01fc245051d008e00482e700261a1415586670cca005c7d480ff0046005400482e70556005c26e8fa7056200fa050c3e309523bcc1f08eec807f13742a082ab053e106405781670012028442d8157007e114c2ce83e10749028626e85410832059c0ac885b007f43447769035007e427a011c01500120b9c00982ab002e1a547d483a90562008c058846f15fa255c5558ad915e20ef4548402380120554155829f0832020a00bc00902ed005600482e700261a1434b8695002a027c33185670ada008c00b80590742174c402401780120b9c34b80130d2a005404f85670046135c33182a501f21a146f18397014211ec3a480db002d028600482e700261a5c34a8015013e198c2b380231bc6135c1cb80f90e9212941e38016813f0a9434281310b6a462471480e102e5008e00a82a500120b9c0098685178a137400a82a501f20024173869500261a1404f84eb02e611ec06780df2626081c27d851319be331c01180bd026a028205ecb01161a2c24587841d160502864b4895b12ba258c20e8966813f004c00482e70d0a1a5c00a9189013d008e0e58022813f0374004832909ba03e424d81cb02aa02f4050809f029e03ec4028479234a058c02a8d5b03bd037607c8009021902f6194849b039602840aa846d01ba0f240b2814d130a08344be4015802a00241738697022a004a00ac01500120b9c34b80130d0a0aac33386651f5202f407fc3110b6a038449140bd8cce135c0048de301fe02f200ac00905ce1a5c0098015022b37cc7d482aa802b002417380130d2e05bc26e869505563ea410b82ab053e004c00482e70d2e3ea408a841902de079c34a821f0012066c26e821b0a261ac45d481cf08a600540a185c902d205c43158d571b4500561948455002a0d743198d5b0e62252c4a28941117e25220e7c51309d6155c22c8483039e1c148e7421f80120b9c26e814f00261a5c0b7821b86520d440ac885b0889081e0b9847b070d05be34280f10bfe05bc10380e10622394a0f3c4dd00120b9c34a869700260aac7d481e7042f0e7471783eb04c1079e004815509ba028419481cb03ce053c23c8023804626144be893d041b1cf44cc41e783960594106898512fa2664159873c83bf0dbc524418f952e2b7c13d8b2c82d319fc4fa89e913de2db44f94105a1520f7c76240c1851e122408280c0829b05345078a41147a290c2788a46829b06bc5e58c6918ca31ac2788c6e82970384718409f931e31b46388c67145e31a4301809e802700240098661064a0ca40058413018a052c27740139096004a05ec155093602f40c783290a6a0534483903d1fde04fc8524165927a127422240bd82aa0ca405e413d87ce0f6c777410d8652216c27340dd9796263c60f8c67145e086c63540bd8a6a13b2041c95715562bc40ac81272069008e4f28aab082e2b6200bcaf713ca2aac56c91410cda)))) (q (q (ReplayFast.packedGroup 6 0x196c34c85850c7600f20d1c8950cfa3ec20cfc19f01f22242029ce5900a5068671c8de8833f22440cf80bd0c3e22020cfc92511ae067c76488c6833f0224045829906360bec38e883526c224320c5c02b006619c407d410d85fa2b1a031c06b031608943458063033e068428c8573030a02a408684e28343062c0318519044a15cc34584a71375067e031818b044a1a2c17382a280c7018c4f180630c1627b40d689e08317062c035d08300d5062e053818b06060bfc560418b88ee02743058fd680c7059c031860b03160c1c23b81e31fae059c2848feb22822b840a988170e46372402f418b82ce018c23b83070c163994284880f101a1f746d88b3e81df03bc07a8ee08313050c94f407d8186484403e4183841e069a094ccf30a06296a037c06f00b619ac407880d02520efc0c183071fae18041af4183973a2e82094c2eb0a4a148c09487531a11039e13380e682fb05f449c896d036625c20bec355057a27ea0bbcb5f00d62d8a0bac6191a9904466c1811082e719b43d841718c121f741be8240825f07c40e0411da4ce1e0a058c60300bd02be058811c808706dc021405f80be2ba408780af1579017e02f815d16ad043e02f8ec916ad017e02f8b41165a14940878153101646340978ae91b4e2b52087cb2d157a04bc02f8b410e1a2ba202fc05f021d036e06d81ba808f0d94023416f87a60802095c3030255059627f86c482b715bc299414d805a071a09ec19f144904ae3038236817f1a0c095405f92d2017c76480be80bf017c0b78ae912d205949018abc80bf017c087cabd02de2ba4057c16512d1017e057805f163e0b845ab840308ee05bc5748aa30606092c7eb40af85c22d5c01d82e116ae11dc02f8b1f169202bc2388b0e815f2d241708b5708ee19cc3c9880d0fba1fb45a980c90421017e170805f111e2d5c23b803b16920444339837517ae2d4a02fc51502de2ba44478aa3051e0b8414d8b5712d20aac59684772316203440587dd0f76017c03a81f303da15a432580af006e053c2c3817f021e053409e405f83c62d5c5968b4902b61f7c2bd805f169e156459c84d50512179c641416f81f22d5c097c969165a462c40587bb21062af41368b3881f3136c00440bf96ae27d407c8b1f02361e4c40687dd017e2d24031847716a603246d8832303c63fac57440f996ae04bc5ab879300762a8c00c81ed03e619ac4fa888f0d3603e40a78b0e825f27d45a4806308ee420c57481af060a04bc56a40bf93ea143401d805b0dca092c05f416582ca2cb20b4c55b0ca23d1a0b2cb39096a14ac7a341639f6e47f4114415d817a09920abc69902ab0b8426d801282a711dc407414f872a145c160414d844a0e9c407869b04f60c0c3358b8f161e40b459c414182860b142a6413da0523b840a08fde826b1654132413180323e2207cc30701f104862ec9120823b42dc85883d91d9d041676e8eb68203040426c896a820711dc0534101820226fc33b810313aa04143c3410380ea040a082c7dd02060404053847713b604146d841038202262c081894b060204744ea806308ee0ad43ac411d8202262c4a58301020614244df867700b61a3c00c81f1054d04361c585170da605b407d8de30a6e374c920817e820b078c3694103820213544e7410189aa258408181010c32187c4d48e5713b10406080861913790406339805b0d1a189430c86c3101a1d8c05382af0202270a081c4930a0e016c73e86190a4a26f2080c5392736147c25a848d092e04740c140ff801226ea07cc50f0c1a18ca078cee51bc503ae1ee813d22ae0f7c77940e981d203ac84740e7863a168c830879681bb148449140d98c3e18645a640cd8f160c6409040cb8cda180c35240bd85ca086400440b3855e017204ec641045e16e4320406181ba0e6a02bc1890845014e71a832a80a319f418d854e809b13f435a87171afd011e26383a2802b011c00a4049a02a0122023c04707be0f6c7654047a16a0f9c76340458d0a0cc2021cd93035100ee0f8801880730b84009401786422b8a00ac1f91d9d001e575830f15ad000e0a88007081e35cc40080cb003a000c09f8015026e3cc200ac007081e200400e8d73019604dc0288007002e35cc06580cf081e200400e8021000604fc01d803901ce2f44026813501fe40dc81d80430876005201dc40f041604dc1e5810501fe16540224003800e05440288017081e200401c8021003a35cc06780cb01ce2f4413c804d00063f3c7f38fed046610ec01d80151fd2082c1e58595026204dc082401587aa005200bd1dd000d00563798789258a0d4c0ff837f0b2a089a003c017002a14b48af847702a214b47c0805104f201347f6813f02ea40ec4fb800702fa0d348d38aeb115a06dc5a14017802e005416f804d00a22f44243801500a639cc0a8848f00ae014404e80470c722ba2023c151090e2f440238051036e018431c8b40813b18e458740618a263c1c2ab405784f205445888047069a2bac0db8b43232a0e9a029c63f08ee2d5a028c1510a5a2f4402983d3081e0fec02880b30732446c7b99115223a445c86e80f708ce166c02b81ff0362054c3c840539e1602044008fdb0196007409f813720490146028804d1375014600a82df002d011e35580d8802b005c02682e7002a0d3435686ab00120544003852d17a2103c1fd8461008e) (ReplayFast.packedGroup 6 0x127c94f8acf164e070c4f7400785c24a7c0038140803f00841b0801f0ade0f3200fcfff003d00c600780df026d007e018802d003e0d84707829b001200cc1d184ab09660b84270403380620d8426391db0cd205340058277248208b40248df8805f07044dd4021807200d414d802f00420da4019800b06da1a1c36884e0806700e41b58021006600bc14d8801010201f41b685f321f6019c139408186d200cc14d82c7058a0db420a924101ae04e40438432807300e400481fd239d00e68e780df09d6002c04082e11c1e138427180390146113201cc08105c213848e7846301aa13ac0058df3079a0ebc707829b00120abc16e85ad0b62080c05084a3004a039414683b303920ffc02a8001032e00e40a1831f04d2458c7ef4057875213bc7ec808500ae10ca043c19103ed015e02b81f681070ecc0a0929e81030ebc0418081019e473a041c3cd04e6030c707829b238e16942d6826f05ae114473440678d0e16a42f24025804a128a029cab916522cf4093855b0a4a194435c404f898e138201ec06700ea00f447288b710ca247c47d8343013100f61c7804f03e607b416086af01363e2201cc0ef01d23d72008c6550cba01fc02d85b51f1100361ba8110800300e4000800d066601740088001001a0ccc02e808902a620343b1808280730004006833300ba00e44948153101a1cbc0ca803b115d00e630c8001001a0ccc02e8089011a054c4068763123613e4486400d800200348fc867300010036439880d0fda00341c688d70002203401c872f010e022c01d8feb03c622cc17f82390c0224ba01cc00100761d9446b803d0072225201ec08901160bfc17c8299118d00e6044808b089d00460a987290bd100060cf887300a60004008883d035e0c144488089010e00e445584d7113e228c286811b095e1314390817880730004008883d00a61bdc38d87db1766228a008c053002206bc41d401180a60c144488089010e004437b817910fa143401e40118e161e0400888691bda014a008c053060a00044488039033e0224043808b0d0e017c13d812b051e0ed43bf833b06120b8414d8e5520dd00060088089011a000448780cb0e3e1f0427c8904819700440008053121e140c0cf88e7060a02240438179035e211201ec4d710f100060298089011a022c01e87f50fe61c7438b80cb0002033428184f901fa0c143f48e330bf624b207ec19f11c103360cf80890116238c3fc88cc8003014c44886bb007a1fcc38b80cb0e1e1fd438d8707007206840cf80cd11c6246c000835711e103360298891007a1fcc38b80cb0dfe067c044808d0a0610f427b864709ae237c47f83050bf61a9201ec8910112023401e80cb0c32246c26b843d11fd032e0448083811a245c27c8908807b1f0401e80830c320e32041c19f11d6245c49483050a06032c497403d8f961c740cf8089011600f447587f911a500f644886270079014e01c885d0c322182008c039033e0224046801110a2215427a80fd0f8e21343838891007204bc42c85e910b900460cf8089011a004418288e309ea1f1c38388eb1122067c2f4862711d200f60908880802314240cf8089011a021c00888e309ea1f2c38d81790362210a008c50911220224046808b0dee06cc38f870b0f821e0427a8011025e244c71989168023014c19e400d8c322212000c5fb002200340008089011a021c04583050a1e0424041843f1c6605ec0bc8491035e03341c040399122067c01c803c81fb0c54044808d09ea1de480e4053862a230201ec03d0112014c28e8ec901fa226c46488bb05fe4d3c9ca828681fb3b24029851d007a0224043808b01fa21bc3fc8fb10ed219f41da812b118d03f6044808b03462262029c03d00a6022c07e813b211204f446481b7108104f6045813b01fa04f4764832911760c6c881413d807a04ec04580fd211204f418781a6827b22ac44d81b7107904ee01e8089011604ec455889b11321fe43b2877b05c620f209dc13b11ae1864469413b807a014c09d808901160bfc17b87650ef61da438383b50e3a056409e8194834f022404582ff05ee1da41da80870256017a0cac087011624bc09588ea82b3150c19e88ef0c3223aa09ec08d011618042fb86450d4504ee09e8ec9027504f618a93c4827722ec18788b881fb00f40d340538112021c04588e7159a22ac3fc8769076a04ac492403d81fa00f402982ef010e02340458f6b02763dfc1168254827702340298087007a056207ec03d00a6021c046808b1ed6038417780df0275014e029803d04ea021c0458d99032a4e64194813d10d61a1c07e4195807a14d40ca40539c6a1e340298535007a02240438f4d0d6e3d0a0cac08701163db435b8f6882b31adc29a8f8a807b0564055803d1d92141c0d6819511dd06b6046808704c618643d287c11c550656044891b118e1f8c486415992421864492403d91f2186447a40398d76145401e819502b206e426d8039055905660ca86bb1f6a0ff40468087035a136c26b839d02b23e120d6c1950d763ed47698ed1115906560468087011637a40ca8d9900a636920cacde91fba02ac0ca8fe30446002c07083b6832b37a49a9808d01163744723876d032a392a01ec6bb011a021c045803d1bd24d646cc8e4724620654456403d89b600f20d3cff90e12088201ecfa70a2a1aec01c82ad0552)) (q (ReplayFast.packedGroup 6 0x1ae43e88fa320462364631846b092e042a014cacd181a047c68b4023814e1e4c406880b0ec61eec0118d0f04da301a011ccf12321006669280a70c51005e31986b30e6a1f4c00b8019240e28741368a64803318646a1401581660762005c1751a9d001e7648029000e420c4dd4007a1060054250802300320e2c28b809109960fcc20486630016001c7c44029a1060054250838b0a2e3b2426586c10cbe0bb422981848047005420483c0802b005400cc6130a2e0e2c8068544802f09ac6a2401584fa145c00b801504a6388c06787e700aa01d4056401784fa00d426c84d50716145c00c809523b6388c20880df1aaa177c0198689210610a40808ba90046015414281a5074e005c0c780630cee066c01482f0804703ec0b6852f050100661c5851708ae006435386ab006e00e401f851700460fe4150402380460ffa01fc38b1bc500e601b838b0032145c22b86ab0d4e117401181ea806f0e2c28b827d006a13642ef90db0822040417480df0066050a01ac38b0a2e00d41c5815108b209f47114035819e1f5c2144033826e12f4265400b88ee1a2c6f58535001601bc85f403190ae3112017c6850d76055a016c3170355004e00280128057135400f402980ca1354225402585fa414a010c1af04621edc6f64001862a1d743bd882f23ce35dc05f833b1bee099c07a85310001007e004800500b9007656e8473033a130a00dca1502ee134c0ed401987161162007c68908ee006c00c800520ce395c2ed800f01361a9c18582df04a200fc06880d510a60cb426a806f0a7e270200dc2d10d1211dc00285db00361a9c06d807e803700ec00c801d000a003c72b801b05be1a2c138819b0bdd00760028e57171d006e14d8a13000a14540bf8837022e12ac1b58370802b183c805400180021f62008c0010e49003e25985670bb6004453a8ff90b161aac02286af0d4e003c23b8e57002a080c1b88e67003e006c00e82cf0551007e02a80b5017605fa00ec6ab0695006e1d3803f222243c48898f71087217d467440158bb6159c008858b0d4e12cc425868904de35e41e184aa80230e14425839309720aa2007c00f0bb61a2470583f30bb645242b385b51cae399c1f685db228a395c2b38a750b1644f410e86ab086238540228ce8801f159c00c85db1cae0f4c2b986890b6a382c1cc83c507860fcc775914908d60fb453a913d043a109c0208e1522de4512002c00504b9001e34485b2800b006c00a801124060b8400280070536002400e800f003e154c1e383d100d207cc0f68a130ace0a3c121831f01c6044c09b84e101a212ec2f6401f801e480c00e82e1000e00942f38007000a0044007920305c2007c01040258b0a382a007d203003a006c00a801105c2001400384e10a22132c25d84bd004a178c00783c703d207bc2a28553238a031c039402583e607b425591c50bca031c47281c4801f002490182e10022003c00284e10a22007400d8015000e178c1e38553015e030494f814102864d4c0bf80910266009419b89e2803f196400f40259fbe051477040218b66198c00fd20109c1007690182e101fd006e90182e100120fd200ac6a90cbe480c170800509961382008d20305c2138a002c0150022001c344800524060b246f38d78802b00440038015003612cc00e80148037006c00ec2e10bcd006e02c86891ffe0a6c061836703160a8400d8036802b0044003800505360aa416485b680230a6c155829b002217847ff816f00fe001490182cd178a006c00a81e9004a075200ac0590bc23ffc0b7807f002900467ff801d000a3b2490182c900220b3414d801f009e19a200fc583026100762f285870381002e0c1817d00c619ea002cde5003a0b840058689000a162400e82e100161a2416a82c70caa3ffc00384e10992138c40e85530041002e0048fff003a002c17082d5003e13840f6858300b20a6c1c4802905ba317c06980e1094604b2014c1ed05c20a6c19682c309460044334401f801600741708004802b011c4024005800a0b547ff81888017016400e82e11ffe0a6c00f800b03ca08d2005c001003e007402c82e1000e3ffc886829b055e12fc00d802b044a07a4012800b0a4e096c1b181071f2e04642178443237e00b48958205005203742d383b302860e7c00a80eb02c216ac0cc807708d203dc134845b1e7100a61d58fd9018a0adc2458463017209a40768028805b184c0048fe32732093a015c05905c207d42f3815a8017007400f801b00b23ffc14d800903d200ac7cb85290d52002c13b9241045a05fc663402b85360094003802b058600b432e85bc805b0c2417084e30ba64764041402b85c2138c13e8613000e0a6c895800b040a03742e985530b4e00862a882910d6e03aa00dc059001200b400d81f50c26024a00fc0070b06161c2d9401d9ffe365494f400f88ee05aa003c021003e001c00783611ffe00c4707829b00121c0402c802e801f0d847ff80311c1e0a6c004802b003a003c7c981fd05ba0b642d782e10bda1382018ce0f05360024061811d05ba07f402b400780420d84707829b0012001c0188113001e13ac33481fd0015001e32e85590cc6008400f8fff06c2383c1ba829b0012003c7c9803101c207f42d285b10ace088c7d08f9705c2052c1d986cd10d609340f180070f2620343ee857d066a00cc0648fd68067) (q (ReplayFast.packedGroup 6 0x5c01a802d2115002e884813f1049000600e8013000200c40148017014a208c019400180162b3400b801305fa2c5c04e8ab510f62c9414c8021104e1ed4000400b8022004c00b8025177a002c61d40258026010c5894011836e3684009809d002e00b402f80110cde06dc56482fd004a0d048534005804e0012017c031152a09ec02f4007805e001a008c011024900de008914c806b004423a403380222b7a018c01115b900b6008832880570044147402980222b82013c697000d007e01380230032007c94f40278022008c00b885b1fda3bcc94f81452145006600880188047004400b8328803f000c8514013800e13640098004803b001c0aa80048037000c757401182ba001a002c0071d92004409a801b000a4a7c1948007017a014a008c0110037001c18480190d7a0d2a00cc85b002f3b240034005802e0064002885a802f005c00cc0f9000d005e0028329000a004200ac4db000d001600384db0009004694f82a902920ae2007c52b0a462c92006c01300f1002e292831502d100262e7825c80030c543bd80010679001e16d8017001a00ec00585c5003e001c004854100160e5c02d803b004d0036004800d001e00545678b1900220bf40258b26802300242a0809d002100560048541013a00ec00c8a8d002a00640048ac700762a34007830300962b2200cc00f0076002400c82fd05fe2a540258a96803319cc01d80090a82027402d824b0d1d005600a8d80801f00340b3800f0b8a0c0401d8ace801f00242a0809d001a003c567803b1b022a3400ac60700bd003e02f80090a820274007801181923602007c009001e150404e8d810c0a004472b801e801f00242a0809d001a003c5a280150ce603ca007c0090cea171c007854680230034584803b171d003e064803b04950026004805d001e005a004c01f001a017c0048b3b00762a6c3038019002227b41cb83071b01004602f8009001a2cec01d8a9b0c0e002c00840199536181c0038011813a360417f8acc80134a7c00f800d002200ec00489ef039a2c9a008c01f09aa016c008401780be00342cb401180be057c02f800d0b2e203c40587bb253e00441368ed48023017c008823f171e003c5578aad0c923cfa007c05f001e0362008c01f0bb60362006c06b014e11dc0a9880d0fba006400682f503c636c434d8ed5003619ac39f8436801b00340f1801c801b006c0538153002e004440687dd08ee1824006857e803b0ffc0539203002e006c304847702a620343ee801f003a420c00c82f503c613542bd855f0ac2156441483d30536202c3dd82af0cae17c43548ed50cd21a241658061165201ec84280e70511007628c86570da5006e03580a70536005c0a9802b1016463440687dd003200742e6801b18e6332466b81a9186d007600c8ce70206203c40687dd0032008c6d84017814e006423b857319be054c40687dd003a420c00b857b0047078c17a4017802e00642ae8b0c802f054c40687dd08ee1a2c04f8016803b007400c8b00803b0074841810d15b900760a9869b0cd610dc76a4019814e0a6c0a9880d0fba11dc00c801ba70a36c200cc01f005212842898011000e029c0a9880d10661d8c3098ed5003a115c209801b21061cfc00c84ff02ca05cc15f8746803b3b540a9880b231a20343da837500463fac6f0801d19d6170c61e4029803e001c168402383c6054c40b8723101a1ed43ee847706ea15f42bf864d0d3a420c2618a5b136630f40fd8c78803720343da8ed51af600660948c3d14b60cbc681401180d6029c0a988170e46204c36d801b00c61504018842f003e0f4c08192a1003200a494f805f230209ec312862304fe126401687ab10da004200dc0190ae619ac00f801b0a82029c0a9880d04562a4c003809d0045006e5478a8d02060064407830f102e1c8c19d8033003600c2019cea5174d006e00c801f000e2a5405380b100363b52018c0a70056054c40b872310261b6c4068103053600c456e817115b500c6081805f003e0f4c0188a93230202dc6e4846b01ee1264134818d0f5621dc008403182e22a545ea80b68053054c40b8723061e02dc087402397521aca00dc4ff0bdd00660538153101a0a6c23b87dd0556078c6d88750802f1824109401580762a7a004c009002a184426d8017037604c200bc1f1002b045400484db061a005403882da802b005400b86bf0a2a107a00bc28b0869005600484db061a005432a865d0672005c81c81bf07e616ca00bced303c1005628a853d048e002426a81811daa051c122830d09b601c45a58b2116aa01b4588400b80ea007a003c4d9000e135400580a700463b541c585170ce6005c189801923f220344058763231a0054309801b0faa121c22b841322fa00c45fb401b959a0a1c60340158ce647e440587bb0d3620341f78015062619ac76a84e500361acc01883491d6e133a00bc8e50fce07b40f9814e801713540118ed5000e0e2c28b8e8b253e00f46928029047600cc2fc86130326005c336800a806712d4019841308ae121c2a487d10fa630746098a1d065e2f22019c105012e06c450e402389aa01d428b838b099612b4080800701e2059c76a85350032023c0c280a901560b0436981d300460d3c014803317fa304c5e48b630cda0bfc0264033869e00cc68e8c49173e19b417f8050806713f409382150f8a) (ReplayFast.packedGroup 3 0x2929f0026001c0008003002e029400e809d0052002c0194007802e029400080030236017c00b8009120e0744091866f000e05fc27d85151daa146c5d184b1001a3a7400790a4801b06dc5668a9b160e0bf412f81871675001e00b89df13c219f414c82bb0e661df430f8fb713e2001c01b40098002005c0068019005a0022006c0170046003418a81b4801b003402f80010ad6102c31a801e801316ec09f81450035000e00980010022097c00b805f1632004c0188aaf062a00b4563800302c62c4a001c013006205140db80031dee2c5c00a8008802300740098031162e06dc009802f0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37266 : (runProg 6 (evenMask 217) (s37266,get4 s37266 0) p37266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h74 h76 h80 h84 h90 h93 h94 h107 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37266 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R Z7161 u74 74),(R u1 Z4 1)⟩,⟨Z943,Z4930,Z943,Z943⟩,⟨Z1857,(R Z5483 u109 109),Z1857,Z1857⟩,⟨(R u62 Z2781 62),(R Z6296 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4171 u20 20) u84 84),(R Z7408 u80 80),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1203 u20 20),Z5045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z5628 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z6656,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4580 u120 120),Z7654,(R u71 Z366 71)⟩,⟨(R u62 Z1510 62),(R (R Z5138 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2356 62),(R Z5780 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,Z6864,Z3386,Z3386⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4811 u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1736,Z5241,Z1736,Z1736⟩,⟨Z2593,Z6004,Z2593,Z2593⟩,⟨Z3618,Z7004,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,Z7232,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4967 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1895,(R Z5510 u93 93),Z1895,Z1895⟩,⟨(R u55 Z2831 55),Z6368,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z271,Z4216,(R Z7455 u80 80),Z271⟩,⟨(R u121 Z1276 121),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z5674 u107 107),Z2067,Z2067⟩,⟨(R u62 Z3193 62),(R Z6740 u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4659 u117 117),Z7706,(R Z464 u26 26)⟩,⟨(R u63 Z1572 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2403,(R Z5809 u107 107),Z2403,Z2403⟩,⟨Z3454,(R Z6892 u74 74),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4846 u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R Z5285 u109 109),Z1761,Z1761⟩,⟨(R u55 Z2631 55),Z6076,(R u55 Z2631 55),(R u55 Z2631 55)⟩,⟨Z3666,(R Z7047 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3995 u76 76) u93 93),Z7265,(R u1 Z39 1)⟩,⟨Z1108,(R Z4993 u107 107),Z1108,Z1108⟩,⟨Z1949,(R Z5549 u93 93),Z1949,Z1949⟩,⟨(R Z2904 u64 64),Z6460,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4339 u109 109),Z7492,(R u7 Z314 7)⟩,⟨Z1370,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1370,Z1370⟩,⟨Z2141,Z5710,Z2141,Z2141⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6783 u28 28) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z548,(R Z4741 u76 76),(R Z7754 u28 28),Z548⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5175 u20 20) u84 84) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2454,(R (R Z5847 u117 117) u120 120),Z2454,Z2454⟩,⟨Z3517,(R Z6922 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z811,(R (R Z4876 u76 76) u109 109),Z811,Z811⟩,⟨Z1791,(R (R Z5423 u93 93) u109 109),Z1791,Z1791⟩,⟨Z2667,(R Z6145 u74 74),Z2667,Z2667⟩,⟨Z3733,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4111 u120 120),(R Z7301 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5021 u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1976,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1976,Z1976⟩,⟨(R u121 Z2960 121),(R Z6548 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4435 u107 107),(R Z7588 u28 28),(R u71 Z332 71)⟩,⟨(R u90 Z1424 90),(R (R Z5120 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5741,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3341,Z6837,Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z4761 u20 20) u76 76) u84 84),Z7794,(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5219 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2516 57),Z5910,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,Z6957,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,Z5452,Z1830,Z1830⟩,⟨(R (R Z2715 u84 84) u120 120),Z6224,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3780,(R (R Z7128 u28 28) u74 74),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,Z7176,(R u1 Z10 1)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1861 108),(R Z5490 u117 117),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u62 Z2789 62),(R (R Z6312 u28 28) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4177 u20 20) u84 84) u120 120),(R Z7431 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1210,(R Z5054 u120 120),Z1210,Z1210⟩,⟨Z2033,(R Z5635 u120 120),Z2033,Z2033⟩,⟨(R u121 Z3059 121),Z6680,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4607 u107 107) u117 117),Z7667,(R u1 Z389 1)⟩,⟨Z1553,(R (R Z5142 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u62 Z2364 62),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3415,Z6872,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5252,Z1746,Z1746⟩,⟨Z2605,Z6024,Z2605,Z2605⟩,⟨Z3635,Z7022,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,Z7246,(R u65 Z27 65)⟩,⟨Z1078,(R (R Z4975 u93 93) u117 117),Z1078,Z1078⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5515 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u55 Z2837 55),Z6404,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨Z291,(R Z4224 u109 109),(R Z7461 u80 80),Z291⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5089 u20 20) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2081 u120 120),(R (R Z5683 u109 109) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3198 126),(R Z6746 u74 74),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z509,(R Z4679 u117 117),Z7713,Z509⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),(R Z5818 u109 109),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3470,(R Z6896 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4855 u76 76) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,(R Z5299 u117 117),Z1765,Z1765⟩,⟨Z2647,Z6092,Z2647,Z2647⟩,⟨Z3677,(R Z7054 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4052 u20 20) u84 84),Z7273,(R u1 Z43 1)⟩,⟨Z1121,(R Z4999 u120 120),Z1121,Z1121⟩,⟨Z1957,(R (R Z5557 u93 93) u107 107),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z6476,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4371 u93 93),Z7516,(R u71 Z319 71)⟩,⟨Z1375,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z1375,Z1375⟩,⟨(R u108 Z2173 108),(R (R Z5721 u107 107) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3320,(R Z6787 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z605,(R (R Z4747 u76 76) u117 117),(R Z7761 u28 28),Z605⟩,⟨(R Z1654 u94 94),(R (R (R Z5180 u20 20) u84 84) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5855,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z4883 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R Z5429 u93 93),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2672,Z6172,Z2672,Z2672⟩,⟨Z3739,(R (R Z7076 u74 74) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4131 u20 20) u84 84),Z7326,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R Z5030 u109 109),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u7 Z1986 7),(R Z5589 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6576,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4447,Z7600,(R u7 Z336 7)⟩,⟨Z1450,(R (R (R Z5124 u20 20) u84 84) u120 120),Z1450,Z1450⟩,⟨Z2299,(R Z5748 u117 117),Z2299,Z2299⟩,⟨Z3355,(R Z6845 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z653,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z7810,Z653⟩,⟨(R u65 Z1698 65),(R Z5225 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z5942,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3594,Z6973,Z3594,Z3594⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4911 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1839 u44 44),(R Z5460 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u55 Z2722 55),Z6244,(R u55 Z2722 55),(R u55 Z2722 55)⟩,⟨Z3800,(R Z7138 u74 74),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R (R Z7192 u28 28) u80 80),(R u1 Z14 1)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨Z1867,(R Z5496 u120 120),Z1867,Z1867⟩,⟨(R u126 Z2816 126),(R Z6325 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4183 u20 20) u84 84),(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5061 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2042,(R Z5644 u120 120),Z2042,Z2042⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6716 u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4624 u109 109),(R Z7689 u28 28),(R u65 Z427 65)⟩,⟨Z1558,(R (R Z5146 u20 20) u84 84),Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R Z5797 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3427,(R Z6884 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4832 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z5265 u120 120),Z1753,Z1753⟩,⟨(R Z2611 u122 122),Z6040,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3644,Z7034,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7252 u28 28),(R u65 Z31 65)⟩,⟨Z1086,(R Z4983 u109 109),Z1086,Z1086⟩,⟨Z1925,(R Z5519 u93 93),Z1925,Z1925⟩,⟨(R u55 Z2848 55),Z6420,(R u55 Z2848 55),(R u55 Z2848 55)⟩⟩,⟨⟨Z296,(R Z4240 u117 117),(R Z7466 u80 80),Z296⟩,⟨Z1352,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1352,Z1352⟩,⟨(R u57 Z2089 57),(R Z5694 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6756,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z518,(R (R Z4712 u117 117) u120 120),(R Z7734 u28 28),Z518⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2418 63),(R Z5826 u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3489,Z6908,Z3489,Z3489⟩⟩,⟨⟨Z771,(R Z4862 u76 76),Z771,Z771⟩,⟨Z1773,(R Z5304 u120 120),Z1773,Z1773⟩,⟨Z2659,(R Z6116 u74 74),Z2659,Z2659⟩,⟨Z3696,(R Z7059 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,Z7290,(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z5008 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1965,(R (R Z5568 u93 93) u117 117),Z1965,Z1965⟩,⟨(R u57 Z2947 57),Z6504,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4405 u93 93) u117 117),Z7531,(R u71 Z324 71)⟩,⟨Z1381,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R (R Z5728 u109 109) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,Z6800,Z3325,Z3325⟩⟩,⟨⟨Z618,(R (R (R Z4753 u20 20) u76 76) u84 84),Z7773,Z618⟩,⟨Z1659,(R (R Z5185 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u108 Z2486 108),(R (R Z5863 u117 117) u120 120),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3546,(R Z6934 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4887 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5435 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2680,Z6188,Z2680,Z2680⟩,⟨Z3758,(R Z7089 u74 74),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7347,(R Z162 u20 20)⟩,⟨(R u71 Z1167 71),(R Z5034 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R Z5595 u120 120),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z340 7),(R Z4523 u109 109),(R Z7633 u28 28),(R u7 Z340 7)⟩,⟨Z1464,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1464,Z1464⟩,⟨(R Z2316 u61 61),(R Z5761 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4777 u76 76),Z7821,Z657⟩,⟨(R u65 Z1704 65),(R Z5230 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2556 u117 117),Z5968,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R Z6982 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4916 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1848,(R Z5469 u117 117),Z1848,Z1848⟩,⟨(R u55 Z2731 55),(R Z6256 u28 28),(R u55 Z2731 55),(R u55 Z2731 55)⟩,⟨Z3806,(R Z7143 u74 74),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7206,(R u1 Z18 1)⟩,⟨Z1047,(R Z4962 u117 117),Z1047,Z1047⟩,⟨Z1885,Z5501,Z1885,Z1885⟩,⟨(R u63 (R u55 Z2827 55) 63),Z6352,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩⟩,⟨⟨Z267,(R Z4199 u93 93),(R (R Z7448 u28 28) u80 80),Z267⟩,⟨(R u57 Z1248 57),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5664 u109 109),Z2052,Z2052⟩,⟨(R Z3119 u122 122),(R Z6732 u74 74),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4636 u109 109) u117 117),Z7699,(R Z436 u74 74)⟩,⟨Z1564,(R (R Z5151 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u126 Z2393 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z6888 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4841 u76 76) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5274 u120 120),Z1757,Z1757⟩,⟨(R u55 Z2620 55),Z6056,(R u55 Z2620 55),(R u55 Z2620 55)⟩,⟨Z3651,(R (R Z7043 u28 28) u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3978 u20 20) u76 76) u84 84),Z7259,Z35⟩,⟨Z1101,(R Z4988 u120 120),Z1101,Z1101⟩,⟨Z1931,(R (R Z5539 u93 93) u120 120),Z1931,Z1931⟩,⟨(R u55 Z2888 55),Z6440,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4315 u93 93),(R Z7474 u80 80),(R u7 Z305 7)⟩,⟨(R Z1363 u28 28),(R (R Z5097 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2100 57),(R Z5699 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6762,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4734 u76 76),(R Z7742 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1620,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1620,Z1620⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z5839 u117 117),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3501,Z6915,Z3501,Z3501⟩⟩,⟨⟨Z779,(R (R (R Z4868 u76 76) u107 107) u109 109),Z779,Z779⟩,⟨Z1787,(R Z5419 u93 93),Z1787,Z1787⟩,⟨Z2663,(R (R Z6132 u28 28) u74 74),Z2663,Z2663⟩,⟨Z3713,(R Z7063 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4099,(R (R Z7297 u28 28) u80 80),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5013 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1972,(R (R Z5574 u93 93) u120 120),Z1972,Z1972⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4413 u93 93),Z7536,(R u71 Z328 71)⟩,⟨Z1390,(R (R Z5115 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 Z2282 108),(R Z5735 u120 120),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3333,Z6831,Z3333,Z3333⟩⟩,⟨⟨Z625,(R (R (R Z4757 u20 20) u76 76) u84 84),Z7779,Z625⟩,⟨(R u1 Z1674 1),(R Z5208 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,(R Z5894 u80 80),Z2507,Z2507⟩,⟨Z3551,(R Z6940 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4894 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨Z2694,Z6204,Z2694,Z2694⟩,⟨Z3763,(R Z7112 u74 74),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4151 u20 20) u84 84),Z7367,(R (R Z188 u76 76) u84 84)⟩,⟨Z1182,(R Z5039 u120 120),Z1182,Z1182⟩,⟨(R u71 Z2007 71),(R Z5613 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),Z6632,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4543 u120 120),(R Z7645 u28 28),(R u7 Z344 7)⟩,⟨(R Z1472 u61 61),(R (R Z5133 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2321 u61 61),(R Z5771 u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3380,Z6856,Z3380,Z3380⟩⟩,⟨⟨Z676,(R (R Z4799 u76 76) u93 93),Z7834,Z676⟩,⟨Z1724,Z5235,Z1724,Z1724⟩,⟨Z2581,Z5984,Z2581,Z2581⟩,⟨Z3614,(R Z6992 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z935,(R Z4923 u93 93),Z935,Z935⟩,⟨(R u108 Z1852 108),(R Z5476 u107 107),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2772,Z6269,Z2772,Z2772⟩,⟨Z3823,(R Z7152 u74 74),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7165 u74 74),(R u1 Z5 1)⟩,⟨Z958,Z4931,Z958,Z958⟩,⟨(R u108 Z1858 108),(R (R Z5484 u109 109) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2783 62),(R Z6300 u80 80),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7417 u80 80),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1205 u20 20),(R Z5047 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R (R Z5629 u109 109) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),Z6664,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4584,Z7657,(R u71 Z367 71)⟩,⟨(R u62 Z1515 62),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),(R (R Z5783 u117 117) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4813 u76 76) u93 93),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1740,Z5242,Z1740,Z1740⟩,⟨Z2596,Z6008,Z2596,Z2596⟩,⟨Z3619,Z7007,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,Z7235,(R u65 Z24 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1897,(R Z5511 u93 93),Z1897,Z1897⟩,⟨(R u63 (R u55 Z2833 55) 63),Z6376,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩⟩,⟨⟨Z287,(R Z4219 u107 107),(R Z7456 u80 80),Z287⟩,⟨(R u121 Z1277 121),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,(R (R Z5676 u107 107) u117 117),Z2071,Z2071⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6741 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z493,(R Z4660 u117 117),Z7707,Z493⟩,⟨Z1574,(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),Z1574,Z1574⟩,⟨(R u63 Z2404 63),(R (R (R Z5811 u107 107) u117 117) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3456,(R Z6893 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R Z4849 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R (R Z5288 u109 109) u117 117),Z1762,Z1762⟩,⟨(R u55 Z2632 55),Z6077,(R u55 Z2632 55),(R u55 Z2632 55)⟩,⟨Z3668,(R Z7050 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3999 u76 76),Z7266,(R u1 Z40 1)⟩,⟨Z1114,(R Z4994 u109 109),Z1114,Z1114⟩,⟨Z1951,(R (R Z5552 u93 93) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2933 57),Z6464,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4340 u109 109),Z7495,(R u7 Z315 7)⟩,⟨Z1372,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1372,Z1372⟩,⟨(R Z2157 u44 44),(R Z5713 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3317,(R Z6784 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z551,(R (R Z4743 u76 76) u109 109),(R Z7756 u28 28),Z551⟩,⟨Z1637,(R (R Z5176 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2458,(R Z5848 u117 117),Z2458,Z2458⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5426 u93 93),Z1794,Z1794⟩,⟨Z2668,(R Z6148 u74 74),Z2668,Z2668⟩,⟨Z3735,(R (R Z7073 u74 74) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4112 u120 120),(R Z7302 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5022 u107 107),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z1977,(R (R Z5584 u93 93) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6552 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4439 u109 109),(R Z7591 u28 28),(R u71 Z333 71)⟩,⟨Z1427,(R (R Z5121 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5743 u117 117),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3351,(R Z6840 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4762 u20 20) u76 76) u84 84),Z7798,(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5220,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z5918,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩,⟨⟨Z864,(R (R Z4908 u20 20) u84 84),Z864,Z864⟩,⟨Z1831,Z5454,Z1831,Z1831⟩,⟨(R Z2716 u84 84),Z6228,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3782,(R (R Z7131 u28 28) u74 74),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R Z7178 u28 28),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R Z4952 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z1862 108),(R Z5491 u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2790 62),(R Z6316 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R Z7435 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5058 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2035,Z5636,Z2035,Z2035⟩,⟨Z3071,Z6704,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4608 u107 107) u117 117),Z7671,(R u1 Z392 1)⟩,⟨Z1554,(R (R Z5143 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R (R (R Z5793 u107 107) u109 109) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3417,Z6875,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1749,(R Z5254 u117 117),Z1749,Z1749⟩,⟨(R Z2607 u122 122),(R Z6029 u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3637,Z7024,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7248 u28 28),(R u65 Z28 65)⟩,⟨Z1079,(R (R Z4976 u93 93) u120 120),Z1079,Z1079⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5516 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6408,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩⟩,⟨⟨Z293,Z4227,(R Z7462 u80 80),Z293⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5090 u20 20) u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2082 u120 120),(R Z5689 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3201 126),Z6753,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z512,(R Z4681 u120 120),Z7718,Z512⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2413 63),(R (R Z5819 u109 109) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,(R Z6898 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z764,(R (R Z4856 u76 76) u120 120),Z764,Z764⟩,⟨Z1768,(R Z5300 u120 120),Z1768,Z1768⟩,⟨Z2648,(R Z6104 u74 74),Z2648,Z2648⟩,⟨Z3689,(R Z7055 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,Z7276,(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),Z5002,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1961,(R (R Z5561 u93 93) u109 109),Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4372 u93 93),Z7520,(R u71 Z320 71)⟩,⟨Z1376,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5722 u107 107) u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3321,(R Z6788 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z606,(R (R Z4748 u76 76) u120 120),Z7769,Z606⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5181 u20 20) u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5857 u117 117) u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3528,Z6927,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z827 1),(R Z4884 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,Z5431,Z1814,Z1814⟩,⟨Z2674,(R Z6176 u80 80),Z2674,Z2674⟩,⟨Z3741,(R (R Z7077 u74 74) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4132 u20 20) u84 84),(R Z7333 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5031 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z5590 u109 109),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6577,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4455 u117 117),Z7602,(R u7 Z337 7)⟩,⟨Z1455,(R (R Z5125 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2304,(R (R Z5757 u107 107) u117 117),Z2304,Z2304⟩,⟨Z3357,(R Z6846 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R (R Z4766 u20 20) u76 76) u84 84),Z7815,Z654⟩,⟨(R u65 Z1700 65),(R (R Z5226 u93 93) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z5956,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3595,Z6976,Z3595,Z3595⟩⟩,⟨⟨Z897,(R (R (R Z4913 u20 20) u84 84) u109 109),Z897,Z897⟩,⟨Z1845,(R Z5461 u120 120),Z1845,Z1845⟩,⟨(R u55 Z2723 55),Z6245,(R u55 Z2723 55),(R u55 Z2723 55)⟩,⟨Z3801,(R Z7139 u74 74),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7193 u80 80),(R u1 Z15 1)⟩,⟨Z1032,(R Z4958 u109 109),Z1032,Z1032⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6328 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4184 u20 20) u84 84),(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5062 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2044,(R (R Z5647 u117 117) u120 120),Z2044,Z2044⟩,⟨(R u108 Z3107 108),Z6723,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4627 u109 109),(R Z7691 u28 28),(R u65 Z428 65)⟩,⟨Z1559,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1559,Z1559⟩,⟨(R u126 Z2388 126),(R (R Z5798 u107 107) u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,(R Z6885 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z4833 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5266,Z1754,Z1754⟩,⟨(R Z2612 u122 122),(R Z6044 u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3645,(R Z7037 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨Z1088,Z4985,Z1088,Z1088⟩,⟨Z1926,(R (R Z5529 u93 93) u120 120),Z1926,Z1926⟩,⟨(R u55 Z2882 55),Z6424,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨Z297,(R Z4243 u120 120),(R Z7468 u80 80),Z297⟩,⟨Z1353,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1353,Z1353⟩,⟨(R u57 Z2091 57),(R Z5695 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u55 Z3228 55) 63),Z6757,(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨Z519,(R Z4716 u117 117),(R Z7736 u28 28),Z519⟩,⟨Z1606,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1606,Z1606⟩,⟨Z2423,(R (R Z5828 u109 109) u117 117),Z2423,Z2423⟩,⟨Z3491,Z6909,Z3491,Z3491⟩⟩,⟨⟨Z774,(R (R Z4864 u76 76) u117 117),Z774,Z774⟩,⟨Z1776,(R (R Z5307 u117 117) u120 120),Z1776,Z1776⟩,⟨(R Z2660 u119 119),(R Z6120 u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3707,(R Z7060 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R Z7293 u80 80),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R Z5009 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1966,(R (R Z5569 u93 93) u120 120),Z1966,Z1966⟩,⟨(R (R u57 Z2948 57) u61 61),Z6508,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4407 u93 93) u117 117),Z7532,(R u71 Z325 71)⟩,⟨Z1384,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1384,Z1384⟩,⟨(R Z2213 u44 44),(R (R Z5729 u109 109) u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,Z6812,Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z7774,Z620⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u108 Z2491 108),(R Z5866 u120 120),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3547,(R Z6937 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4890 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2683,Z6192,Z2683,Z2683⟩,⟨Z3759,(R Z7098 u74 74),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4139 u20 20) u84 84),(R Z7356 u28 28),Z163⟩,⟨(R u71 Z1169 71),Z5036,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1995 7),(R Z5604 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6596,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4528,Z7637,(R u7 Z341 7)⟩,⟨(R Z1469 u61 61),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2318 u61 61),(R (R Z5764 u109 109) u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,Z6851,Z3375,Z3375⟩⟩,⟨⟨Z660,(R Z4778 u76 76),Z7824,Z660⟩,⟨Z1706,(R (R Z5231 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2560,(R Z5972 u80 80),Z2560,Z2560⟩,⟨Z3610,Z6983,Z3610,Z3610⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1849 108),(R Z5470 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u55 Z2732 55),Z6260,(R u55 Z2732 55),(R u55 Z2732 55)⟩,⟨Z3808,(R Z7146 u74 74),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7218,(R u65 Z20 65)⟩,⟨Z1049,(R Z4963 u120 120),Z1049,Z1049⟩,⟨Z1888,(R (R Z5503 u117 117) u120 120),Z1888,Z1888⟩,⟨(R u55 Z2828 55),Z6356,(R u55 Z2828 55),(R u55 Z2828 55)⟩⟩,⟨⟨Z268,Z4203,(R (R Z7450 u28 28) u80 80),Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5066 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2053,Z5666,Z2053,Z2053⟩,⟨(R u62 Z3190 62),(R (R Z6733 u74 74) u80 80),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z453,(R (R Z4639 u109 109) u120 120),Z7700,Z453⟩,⟨(R u63 Z1566 63),(R (R Z5152 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2394 126),(R (R Z5804 u107 107) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z6889 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4842 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R (R Z5277 u107 107) u109 109),Z1758,Z1758⟩,⟨Z2623,Z6060,Z2623,Z2623⟩,⟨Z3658,(R Z7044 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7260,(R u1 Z36 1)⟩,⟨Z1103,Z4989,Z1103,Z1103⟩,⟨Z1937,(R (R Z5542 u93 93) u107 107),Z1937,Z1937⟩,⟨Z2890,Z6444,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z306 7),Z4319,(R Z7476 u80 80),(R u7 Z306 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2117 121),Z5700,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3302 126),(R Z6764 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4738 u76 76),(R Z7743 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5172 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5840 u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,Z6918,Z3503,Z3503⟩⟩,⟨⟨Z780,(R (R Z4869 u76 76) u107 107),Z780,Z780⟩,⟨Z1788,(R Z5420 u93 93),Z1788,Z1788⟩,⟨(R Z2664 u119 119),(R Z6136 u74 74),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3716,(R (R Z7068 u74 74) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4105 u117 117),(R Z7298 u80 80),(R Z87 u74 74)⟩,⟨(R u7 Z1137 7),(R Z5017 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1973,(R Z5575 u93 93),Z1973,Z1973⟩,⟨(R u121 Z2957 121),(R Z6536 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4416 u93 93),Z7572,(R u71 Z329 71)⟩,⟨Z1391,(R (R Z5116 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u108 Z2285 108),Z5736,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3335,Z6832,Z3335,Z3335⟩⟩,⟨⟨Z626,(R (R (R Z4758 u20 20) u76 76) u84 84),Z7780,Z626⟩,⟨(R u1 Z1675 1),Z5209,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z5898,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z6941 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1824,Z5448,Z1824,Z1824⟩,⟨Z2695,Z6208,Z2695,Z2695⟩,⟨Z3764,(R Z7119 u74 74),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4161 u20 20) u84 84),Z7375,(R Z189 u76 76)⟩,⟨Z1197,Z5040,Z1197,Z1197⟩,⟨(R u71 Z2010 71),(R (R Z5617 u107 107) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6636,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R Z7646 u28 28),(R u71 Z361 71)⟩,⟨(R Z1473 u61 61),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2348,(R Z5776 u120 120),Z2348,Z2348⟩,⟨Z3382,Z6857,Z3382,Z3382⟩⟩,⟨⟨Z677,(R Z4800 u76 76),Z7846,Z677⟩,⟨Z1726,Z5237,Z1726,Z1726⟩,⟨Z2582,Z5988,Z2582,Z2582⟩,⟨Z3615,(R Z6995 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R Z938 u20 20),Z4924,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1853 108),(R (R Z5478 u107 107) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2774 62),Z6272,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3824,(R Z7156 u74 74),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R Z7170 u74 74),(R u1 Z6 1)⟩,⟨Z961,(R Z4933 u117 117),Z961,Z961⟩,⟨(R u108 Z1859 108),(R Z5486 u109 109),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2786 62),(R Z6304 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z194,(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7420 u80 80),Z194⟩,⟨Z1206,(R Z5048 u120 120),Z1206,Z1206⟩,⟨(R Z2024 u119 119),Z5632,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u121 Z3046 121),Z6665,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4595 u107 107),Z7661,(R u71 Z370 71)⟩,⟨(R u62 Z1516 62),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),(R (R Z5790 u107 107) u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,Z6867,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z4814 u76 76) u93 93),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1741,(R Z5243 u117 117),Z1741,Z1741⟩,⟨Z2599,Z6012,Z2599,Z2599⟩,⟨Z3620,Z7010,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,Z7239,(R u65 Z25 65)⟩,⟨Z1076,(R (R Z4971 u93 93) u109 109),Z1076,Z1076⟩,⟨(R Z1919 u109 109),(R (R Z5512 u93 93) u107 107),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6380,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩⟩,⟨⟨Z288,(R Z4220 u107 107),(R Z7458 u80 80),Z288⟩,⟨(R u90 Z1316 90),(R (R Z5071 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2077 u120 120),(R (R Z5677 u107 107) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3195 126),(R Z6742 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z499,(R Z4663 u120 120),Z7710,Z499⟩,⟨Z1584,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1584,Z1584⟩,⟨(R u63 Z2407 63),(R (R Z5812 u107 107) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,(R Z6894 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R Z4852 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,Z5292,Z1763,Z1763⟩,⟨Z2642,Z6080,Z2642,Z2642⟩,⟨Z3671,(R Z7051 u74 74),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u76 76),Z7267,(R u1 Z41 1)⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨Z1953,(R (R Z5553 u93 93) u107 107),Z1953,Z1953⟩,⟨(R u57 Z2935 57),Z6468,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),Z7506,(R u7 Z317 7)⟩,⟨Z1373,(R (R (R Z5104 u20 20) u84 84) u93 93),Z1373,Z1373⟩,⟨(R Z2159 u44 44),(R Z5714 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3318,(R Z6785 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4745 u76 76),(R Z7757 u28 28),Z557⟩,⟨Z1650,(R (R Z5178 u20 20) u84 84),Z1650,Z1650⟩,⟨Z2463,(R Z5850 u120 120),Z2463,Z2463⟩,⟨Z3521,Z6924,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R (R Z5427 u93 93) u117 117),Z1797,Z1797⟩,⟨Z2669,(R Z6152 u74 74),Z2669,Z2669⟩,⟨Z3737,(R (R Z7074 u74 74) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,Z7314,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5027 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z5587,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6560 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4440 u109 109),Z7597,Z334⟩,⟨(R u90 Z1433 90),(R (R Z5122 u20 20) u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5744 u120 120),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3352,(R Z6842 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R (R Z4763 u20 20) u76 76) u84 84),Z7801,(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5222 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z5930,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,Z6965,Z3591,Z3591⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4909 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6236 u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3795,(R (R Z7135 u28 28) u74 74),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7182,(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z4953,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,Z5492,Z1863,Z1863⟩,⟨(R u62 Z2792 62),(R Z6320 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4179 u20 20) u84 84) u120 120),(R Z7438 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2038,(R Z5639 u117 117),Z2038,Z2038⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6713 u74 74),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4611 u107 107) u120 120),Z7673,(R u1 Z398 1)⟩,⟨Z1555,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1555,Z1555⟩,⟨(R u62 Z2367 62),(R (R Z5794 u107 107) u109 109),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z6876,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4824 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1750,Z5262,Z1750,Z1750⟩,⟨(R Z2608 u122 122),(R Z6032 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3641,Z7025,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7249 u28 28),(R u65 Z29 65)⟩,⟨Z1080,(R Z4977 u93 93),Z1080,Z1080⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5517 u93 93) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2840 55) 63),(R Z6412 u28 28),(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩⟩,⟨⟨Z294,Z4228,(R Z7463 u80 80),Z294⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5091 u20 20) u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2083,(R Z5690 u120 120),Z2083,Z2083⟩,⟨(R u126 Z3202 126),(R Z6754 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z514,(R Z4683 u120 120),Z7730,Z514⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2415 63),(R (R Z5820 u109 109) u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3472,(R Z6899 u74 74),Z3472,Z3472⟩⟩,⟨⟨Z768,(R Z4857 u76 76),Z768,Z768⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨Z2649,(R Z6108 u74 74),Z2649,Z2649⟩,⟨Z3690,(R Z7056 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,Z7278,(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R Z5003 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1962,Z1962⟩,⟨(R u57 Z2945 57),(R Z6496 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4391 u93 93) u109 109),(R Z7522 u28 28),(R u71 Z321 71)⟩,⟨Z1377,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1377,Z1377⟩,⟨Z2207,(R Z5723 u107 107),Z2207,Z2207⟩,⟨Z3322,(R Z6790 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z609,(R Z4749 u76 76),Z7770,Z609⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5858 u117 117),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3531,Z6929,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4885 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),Z5433,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2677,Z6180,Z2677,Z2677⟩,⟨Z3754,(R (R Z7080 u74 74) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4133 u20 20) u84 84) u93 93),Z7337,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5032 u109 109) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z5592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6580,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4456 u117 117),Z7603,(R u7 Z338 7)⟩,⟨Z1459,(R (R Z5127 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2310,(R (R Z5758 u107 107) u120 120),Z2310,Z2310⟩,⟨Z3359,Z6848,Z3359,Z3359⟩⟩,⟨⟨Z655,(R Z4771 u76 76),Z7818,Z655⟩,⟨(R u65 Z1701 65),(R (R Z5227 u93 93) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z5960 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6979,Z3596,Z3596⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4914 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u108 Z1846 108),Z5462,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2725,Z6248,Z2725,Z2725⟩,⟨Z3803,(R Z7140 u74 74),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R Z7196 u80 80),(R u1 Z16 1)⟩,⟨Z1044,Z4960,Z1044,Z1044⟩,⟨Z1876,(R Z5499 u117 117),Z1876,Z1876⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6332 u80 80),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4195,(R (R Z7446 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5063 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2047,Z5657,Z2047,Z2047⟩,⟨(R u108 Z3116 108),Z6725,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4632 u109 109),Z7697,(R u65 Z430 65)⟩,⟨(R u63 Z1560 63),(R (R (R Z5149 u20 20) u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2390 126),(R (R Z5799 u107 107) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3441,(R (R Z6886 u74 74) u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z4836 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R Z5268 u107 107),Z1755,Z1755⟩,⟨Z2613,Z6048,Z2613,Z2613⟩,⟨Z3647,(R (R Z7038 u74 74) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,Z7257,(R u65 Z33 65)⟩,⟨Z1089,Z4986,Z1089,Z1089⟩,⟨Z1927,(R Z5537 u93 93),Z1927,Z1927⟩,⟨(R u55 Z2884 55),Z6428,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨Z298,(R Z4244 u120 120),(R Z7469 u80 80),Z298⟩,⟨Z1358,(R (R Z5095 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u57 Z2095 57),Z5696,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z6758,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4724 u120 120),(R Z7738 u28 28),(R Z540 u76 76)⟩,⟨Z1608,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1608,Z1608⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z5829 u109 109) u120 120),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3498,Z6911,Z3498,Z3498⟩⟩,⟨⟨Z775,(R (R Z4865 u76 76) u120 120),Z775,Z775⟩,⟨Z1777,(R Z5310 u120 120),Z1777,Z1777⟩,⟨(R Z2661 u119 119),(R Z6124 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3708,(R Z7061 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4091 u109 109),(R Z7294 u80 80),(R u65 Z67 65)⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨Z1969,(R Z5570 u93 93),Z1969,Z1969⟩,⟨(R u121 Z2954 121),Z6512,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4408 u93 93) u117 117),Z7533,(R u71 Z326 71)⟩,⟨Z1387,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1387,Z1387⟩,⟨(R u108 Z2279 108),(R Z5730 u109 109),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3328,Z6823,Z3328,Z3328⟩⟩,⟨⟨Z621,(R (R (R Z4755 u20 20) u76 76) u84 84),Z7776,Z621⟩,⟨(R u1 Z1666 1),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2497 108),Z5878,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3548,(R Z6938 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4891 u76 76) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5438,Z1819,Z1819⟩,⟨(R Z2689 u20 20),(R Z6196 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3760,(R Z7101 u74 74),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4140 u20 20) u84 84),(R Z7359 u28 28),(R Z164 u20 20)⟩,⟨(R u71 Z1172 71),Z5037,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5608 u107 107),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u57 Z3020 57),Z6604,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4539 u117 117),Z7641,(R u7 Z342 7)⟩,⟨(R Z1470 u61 61),(R (R Z5131 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2319 u61 61),(R (R Z5765 u109 109) u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,Z6853,Z3376,Z3376⟩⟩,⟨⟨Z663,(R (R Z4780 u76 76) u117 117),Z7825,Z663⟩,⟨Z1712,(R (R Z5232 u93 93) u120 120),Z1712,Z1712⟩,⟨Z2572,Z5976,Z2572,Z2572⟩,⟨Z3611,Z6986,Z3611,Z3611⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,Z5471,Z1850,Z1850⟩,⟨(R u55 Z2735 55),Z6264,(R u55 Z2735 55),(R u55 Z2735 55)⟩,⟨Z3809,(R Z7147 u74 74),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7221,(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),Z4964,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1893,(R Z5506 u120 120),Z1893,Z1893⟩,⟨(R u55 Z2829 55),Z6360,(R u55 Z2829 55),(R u55 Z2829 55)⟩⟩,⟨⟨Z269,Z4204,(R (R Z7451 u28 28) u80 80),Z269⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5067 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2054,(R (R Z5672 u107 107) u109 109),Z2054,Z2054⟩,⟨(R u62 Z3191 62),(R Z6737 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4640 u109 109) u120 120),Z7703,(R Z461 u26 26)⟩,⟨(R u63 Z1569 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2401,(R Z5805 u107 107),Z2401,Z2401⟩,⟨Z3447,(R Z6890 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z742 71),(R Z4843 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R Z5278 u107 107),Z1759,Z1759⟩,⟨(R u55 Z2626 55),(R Z6064 u28 28),(R u55 Z2626 55),(R u55 Z2626 55)⟩,⟨Z3663,(R Z7045 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u76 76),Z7262,(R u1 Z37 1)⟩,⟨Z1105,Z4991,Z1105,Z1105⟩,⟨Z1945,(R (R Z5547 u93 93) u117 117),Z1945,Z1945⟩,⟨Z2891,Z6452,Z2891,Z2891⟩⟩,⟨⟨(R u7 Z308 7),Z4324,(R Z7481 u80 80),(R u7 Z308 7)⟩,⟨Z1368,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1368,Z1368⟩,⟨(R u121 Z2119 121),(R Z5705 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3303 126),Z6773,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4739 u76 76),(R Z7746 u28 28),(R Z545 u107 107)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5173 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5841,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩,⟨⟨Z782,(R (R (R Z4872 u76 76) u107 107) u117 117),Z782,Z782⟩,⟨Z1789,(R Z5421 u93 93),Z1789,Z1789⟩,⟨(R Z2665 u119 119),(R Z6140 u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3719,(R (R Z7070 u74 74) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4107 u117 117),(R Z7299 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5018 u120 120),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z1974,(R (R Z5577 u93 93) u117 117),Z1974,Z1974⟩,⟨(R u121 Z2958 121),(R Z6544 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4428,Z7579,(R u71 Z330 71)⟩,⟨Z1393,(R (R Z5117 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5739 u117 117),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3337,Z6833,Z3337,Z3337⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z7782,(R Z646 u93 93)⟩,⟨(R u1 Z1677 1),Z5210,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z5902,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R Z6944 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4904 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5450 u117 117),Z1825,Z1825⟩,⟨Z2700,Z6212,Z2700,Z2700⟩,⟨Z3776,(R Z7122 u74 74),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4163 u20 20) u84 84),Z7383,(R Z190 u84 84)⟩,⟨Z1198,(R Z5043 u117 117),Z1198,Z1198⟩,⟨(R u71 Z2012 71),(R Z5625 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6644,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4576 u117 117),(R Z7649 u28 28),(R u71 Z363 71)⟩,⟨(R u62 Z1504 62),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2351 62),Z5777,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z6858,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z4801 u76 76),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1729,(R Z5238 u107 107),Z1729,Z1729⟩,⟨Z2584,(R Z5992 u28 28),Z2584,Z2584⟩,⟨Z3616,(R Z6998 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z940 u20 20),Z4927,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1854,(R Z5479 u107 107),Z1854,Z1854⟩,⟨(R u62 Z2777 62),Z6276,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3825,(R Z7158 u74 74),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7173 u80 80),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),(R Z4934 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1860,Z5488,Z1860,Z1860⟩,⟨(R u62 Z2787 62),(R Z6308 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7428 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1207 u20 20),(R (R Z5051 u117 117) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z6668,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4603 u107 107),Z7665,Z387⟩,⟨(R u62 Z1520 62),(R (R Z5141 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),(R (R Z5791 u107 107) u109 109),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3413,Z6869,Z3413,Z3413⟩⟩,⟨⟨Z705,(R (R Z4820 u76 76) u93 93),Z705,Z705⟩,⟨Z1743,(R Z5244 u120 120),Z1743,Z1743⟩,⟨Z2602,Z6020,Z2602,Z2602⟩,⟨Z3633,Z7016,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,Z7242,(R u65 Z26 65)⟩,⟨Z1077,(R Z4973 u93 93),Z1077,Z1077⟩,⟨(R Z1920 u117 117),(R (R Z5513 u93 93) u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6392,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩⟩,⟨⟨Z290,(R Z4221 u109 109),(R Z7459 u80 80),Z290⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2079 u120 120),(R Z5680 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3197 126),(R Z6743 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z503,Z4668,Z7712,Z503⟩,⟨(R Z1600 u93 93),(R (R (R Z5159 u20 20) u84 84) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2408,(R Z5817 u109 109),Z2408,Z2408⟩,⟨Z3469,(R Z6895 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z4853 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,(R Z5295 u120 120),Z1764,Z1764⟩,⟨Z2643,Z6084,Z2643,Z2643⟩,⟨Z3675,(R (R Z7053 u74 74) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4036 u76 76) u117 117),Z7270,(R u1 Z42 1)⟩,⟨Z1118,(R Z4998 u117 117),Z1118,Z1118⟩,⟨Z1954,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1954,Z1954⟩,⟨(R u57 Z2936 57),Z6472,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4359 u120 120),Z7510,(R u71 Z318 71)⟩,⟨Z1374,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1374,Z1374⟩,⟨(R u108 Z2164 108),Z5715,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3319,(R Z6786 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4746 u76 76),(R Z7760 u28 28),Z599⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2469,(R Z5854 u120 120),Z2469,Z2469⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4881 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R (R Z5428 u93 93) u120 120),Z1803,Z1803⟩,⟨Z2671,(R Z6160 u74 74),Z2671,Z2671⟩,⟨Z3738,(R (R Z7075 u74 74) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4124 u20 20) u84 84),(R Z7322 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5029 u109 109),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u7 Z1984 7),Z5588,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4443,Z7599,(R u7 Z335 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2297,(R (R Z5747 u117 117) u120 120),Z2297,Z2297⟩,⟨Z3353,(R Z6843 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z7806,Z652⟩,⟨(R u65 Z1695 65),(R Z5223 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z5934,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3593,(R Z6972 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4910 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R (R Z2718 u84 84) u120 120),Z6240,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3799,(R Z7137 u74 74),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7191 u80 80),(R u1 Z13 1)⟩,⟨Z969,Z4954,Z969,Z969⟩,⟨(R u108 Z1864 108),(R Z5495 u117 117),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 Z2815 126),(R Z6324 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R Z7442 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5060 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2041,(R Z5643 u117 117),Z2041,Z2041⟩,⟨(R (R Z3093 u28 28) u64 64),Z6715,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4623 u109 109),(R Z7688 u28 28),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2368 62),(R Z5796 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,Z6881,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z714 7),(R Z4826 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z5264 u117 117),Z1752,Z1752⟩,⟨(R Z2610 u122 122),Z6036,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3642,Z7029,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨Z1924,(R (R Z5518 u93 93) u120 120),Z1924,Z1924⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6416,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩⟩,⟨⟨Z295,(R Z4239 u117 117),(R Z7465 u80 80),Z295⟩,⟨Z1341,(R (R Z5092 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u57 Z2086 57),Z5693,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6755,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z515,(R (R Z4711 u117 117) u120 120),(R Z7733 u28 28),Z515⟩,⟨(R Z1604 u127 127),(R (R (R Z5163 u20 20) u84 84) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2417 63),(R Z5821 u109 109),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3488,Z6901,Z3488,Z3488⟩⟩,⟨⟨Z770,(R (R Z4860 u76 76) u109 109),Z770,Z770⟩,⟨Z1771,(R Z5303 u117 117),Z1771,Z1771⟩,⟨Z2655,(R (R Z6112 u74 74) u80 80),Z2655,Z2655⟩,⟨Z3691,(R (R Z7058 u28 28) u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,Z7285,(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R Z5004 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1963,Z1963⟩,⟨(R u57 Z2946 57),Z6500,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4402 u93 93),(R Z7525 u28 28),(R u71 Z322 71)⟩,⟨Z1378,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1378,Z1378⟩,⟨(R Z2210 u44 44),(R Z5725 u109 109),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3324,(R Z6791 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z615,(R (R (R Z4751 u20 20) u76 76) u84 84),Z7771,Z615⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u108 Z2485 108),(R Z5860 u120 120),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3545,(R Z6932 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4886 u76 76) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),(R Z5434 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2678,Z6184,Z2678,Z2678⟩,⟨Z3756,(R Z7086 u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z152,(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7343 u28 28),Z152⟩,⟨(R u71 Z1163 71),(R (R Z5033 u109 109) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z5594 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6584,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4459 u120 120),Z7610,(R u7 Z339 7)⟩,⟨Z1461,(R (R Z5128 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2313,(R Z5759 u107 107),Z2313,Z2313⟩,⟨Z3372,Z6849,Z3372,Z3372⟩⟩,⟨⟨Z656,(R Z4774 u76 76),Z7820,Z656⟩,⟨(R u65 Z1703 65),(R Z5229 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2548 121),Z5964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3608,Z6980,Z3608,Z3608⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4915 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1847,Z5466,Z1847,Z1847⟩,⟨Z2726,Z6252,Z2726,Z2726⟩,⟨Z3805,(R Z7142 u74 74),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7200 u80 80),(R u1 Z17 1)⟩,⟨Z1046,Z4961,Z1046,Z1046⟩,⟨Z1879,(R Z5500 u120 120),Z1879,Z1879⟩,⟨(R u55 Z2826 55),(R Z6340 u80 80),(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z247,Z4196,(R (R Z7447 u28 28) u80 80),Z247⟩,⟨Z1235,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1235,Z1235⟩,⟨Z2050,(R Z5659 u117 117),Z2050,Z2050⟩,⟨(R u108 Z3117 108),Z6726,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4635 u109 109) u117 117),Z7698,(R u65 Z431 65)⟩,⟨(R u63 Z1563 63),(R (R Z5150 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2391 126),(R Z5800 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z6887 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4838 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5269 u109 109),Z1756,Z1756⟩,⟨(R u55 Z2619 55),Z6052,(R u55 Z2619 55),(R u55 Z2619 55)⟩,⟨Z3649,(R Z7042 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3976 u76 76),Z7258,(R u65 Z34 65)⟩,⟨Z1100,(R Z4987 u117 117),Z1100,Z1100⟩,⟨Z1928,(R (R Z5538 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u55 Z2885 55),Z6432,(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R u7 Z304 7),Z4248,(R Z7472 u80 80),(R u7 Z304 7)⟩,⟨Z1360,(R (R Z5096 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u57 Z2099 57),(R Z5698 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z6759,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7739 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1614,Z1614⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R Z5832 u109 109) u117 117) u120 120),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3500,Z6912,Z3500,Z3500⟩⟩,⟨⟨Z777,(R Z4866 u76 76),Z777,Z777⟩,⟨Z1779,(R Z5418 u93 93),Z1779,Z1779⟩,⟨(R Z2662 u119 119),(R Z6128 u74 74),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3710,(R Z7062 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u109 109),(R Z7295 u80 80),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5012 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1971,(R (R Z5573 u93 93) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2955 121),Z6516,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4411 u93 93) u120 120),Z7534,(R u71 Z327 71)⟩,⟨Z1389,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1389,Z1389⟩,⟨(R u108 Z2280 108),(R Z5734 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3331,Z6827,Z3331,Z3331⟩⟩,⟨⟨Z623,(R (R (R Z4756 u20 20) u76 76) u84 84),Z7777,Z623⟩,⟨(R u1 Z1672 1),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u80 80),Z5886,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3550,(R Z6939 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z4892 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1821,(R Z5439 u117 117),Z1821,Z1821⟩,⟨(R Z2691 u20 20),Z6200,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3762,(R (R Z7108 u28 28) u74 74),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4145 u20 20) u84 84),Z7364,(R Z166 u20 20)⟩,⟨(R Z1177 u119 119),(R Z5038 u117 117),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z5609 u109 109),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u57 Z3021 57),Z6620,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4540 u117 117),(R Z7643 u28 28),(R u7 Z343 7)⟩,⟨(R Z1471 u61 61),(R (R Z5132 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2320 u61 61),(R Z5770 u117 117),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,Z6854,Z3378,Z3378⟩⟩,⟨⟨Z665,(R (R Z4781 u76 76) u120 120),Z7830,Z665⟩,⟨Z1723,(R Z5233 u93 93),Z1723,Z1723⟩,⟨Z2576,Z5980,Z2576,Z2576⟩,⟨Z3613,Z6990,Z3613,Z3613⟩⟩,⟨⟨Z917,(R (R Z4919 u20 20) u84 84),Z917,Z917⟩,⟨Z1851,(R Z5475 u107 107),Z1851,Z1851⟩,⟨(R Z2744 u61 61),Z6268,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3821,(R Z7150 u74 74),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7228 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4966 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1894,(R Z5509 u93 93),Z1894,Z1894⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z6364 u28 28),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩⟩,⟨⟨Z270,Z4215,(R Z7453 u80 80),Z270⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5068 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2055,(R Z5673 u107 107),Z2055,Z2055⟩,⟨(R u62 Z3192 62),(R (R Z6738 u28 28) u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z462,(R Z4644 u109 109),Z7705,Z462⟩,⟨(R u63 Z1571 63),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2402,(R (R Z5807 u107 107) u117 117),Z2402,Z2402⟩,⟨Z3451,(R (R Z6891 u28 28) u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4845 u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z5283 u107 107),Z1760,Z1760⟩,⟨(R u55 Z2630 55),Z6068,(R u55 Z2630 55),(R u55 Z2630 55)⟩,⟨Z3665,(R Z7046 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u76 76),Z7263,(R u1 Z38 1)⟩,⟨Z1106,Z4992,Z1106,Z1106⟩,⟨Z1948,(R (R Z5548 u93 93) u120 120),Z1948,Z1948⟩,⟨Z2897,(R Z6456 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z309 7),Z4328,(R Z7486 u80 80),(R u7 Z309 7)⟩,⟨Z1369,(R (R Z5100 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2136,(R Z5709 u109 109),Z2136,Z2136⟩,⟨(R u126 Z3306 126),(R Z6782 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R Z4740 u76 76),(R Z7748 u28 28),Z547⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z5843 u117 117),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3506,Z6920,Z3506,Z3506⟩⟩,⟨⟨Z783,(R (R (R Z4873 u76 76) u107 107) u120 120),Z783,Z783⟩,⟨Z1790,(R (R Z5422 u93 93) u107 107),Z1790,Z1790⟩,⟨Z2666,(R Z6144 u74 74),Z2666,Z2666⟩,⟨Z3722,(R (R Z7071 u74 74) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4108 u117 117),(R Z7300 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1975,(R (R Z5578 u93 93) u120 120),Z1975,Z1975⟩,⟨(R u121 Z2959 121),(R Z6545 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4431,Z7582,(R u71 Z331 71)⟩,⟨(R u90 Z1421 90),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5740 u120 120),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3339,Z6834,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z7789,(R Z647 u109 109)⟩,⟨(R u1 Z1678 1),Z5216,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2515 57),Z5906,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3575,Z6953,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4906 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5451 u120 120),Z1828,Z1828⟩,⟨(R (R Z2714 u84 84) u120 120),Z6216,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3778,(R Z7126 u74 74),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4168 u20 20) u84 84),(R Z7405 u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨Z1202,(R Z5044 u120 120),Z1202,Z1202⟩,⟨(R u71 Z2016 71),(R Z5626 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6648,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4579 u120 120),(R Z7650 u28 28),(R u71 Z364 71)⟩,⟨(R u62 Z1509 62),(R (R Z5136 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2354 62),(R Z5779 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6861,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z4809 u76 76) u117 117),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1735,Z5240,Z1735,Z1735⟩,⟨Z2586,Z5996,Z2586,Z2586⟩,⟨Z3617,Z7003,Z3617,Z3617⟩⟩,⟨⟨(R Z942 u20 20),(R Z4929 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1856,(R Z5482 u109 109),Z1856,Z1856⟩,⟨(R u62 Z2780 62),Z6284,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3827,(R Z7160 u74 74),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37266 ok37266)
