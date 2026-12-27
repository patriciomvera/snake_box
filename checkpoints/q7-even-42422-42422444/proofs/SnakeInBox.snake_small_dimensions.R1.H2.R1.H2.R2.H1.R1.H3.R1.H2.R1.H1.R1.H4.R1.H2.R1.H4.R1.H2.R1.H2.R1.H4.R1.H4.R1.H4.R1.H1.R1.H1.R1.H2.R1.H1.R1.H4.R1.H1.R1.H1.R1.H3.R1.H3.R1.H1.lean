import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34203 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359083) (lf 57349) (lf 57349)) (node (lf 15369281699) (lf 1026915279751938092) (lf 15369281699) (lf 15369281699)) (node (lf 101553901350691461298454544) (lf 138001461329958) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906726061) (lf 999903580947988502) (lf 15906726061) (lf 15906726061))) (node (node (lf 221195) (lf 128652189450280) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 126450682888250) (lf 3288719399) (lf 3288719399)) (node (lf 9076770979996205891734) (lf 7453115184498247565320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023651) (lf 127555698212902) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1053962168901124186) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 136355146301546) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 8191246156226359771144) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 936859785516154954) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 94562832187432) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1035941177349128326) (lf 9150639026026098540640) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603345245796859940) (lf 972881982512627724) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3359031))) (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 8855491092258906521644) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 138004279935018) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058063) (lf 104465953931290) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 774704907278172292) (lf 123154631229498) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 1053968763756265530) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 7231799291609604079624) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 104465954062378) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474325) (lf 9150359765465805717532) (lf 14295474325) (lf 14295474325)) (node (lf 12819284142) (lf 1026940568519524424) (lf 12819284142) (lf 12819284142)) (node (lf 122610245099679) (lf 6272559594774731063308) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326217) (lf 972886383914582086) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 14227767336) (lf 86322065875085) (lf 86322065875085)) (node (lf 7181393995) (lf 1130512367248523272) (lf 7181393995) (lf 7181393995)) (node (lf 13208400238163494748198) (lf 7305649324896429572116) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 963870381587365942) (lf 129204361732267) (lf 129204361732267)) (node (lf 117112149942421) (lf 138003608961118) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1044926384021225508) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1433735) (lf 15033524320) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 123159530176596) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 7305658325498614562824) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1693419988264583256) (lf 972881984928546864) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14429708439) (lf 125354795368476) (lf 14429708439) (lf 14429708439)) (node (lf 15235326147) (lf 1117021358502264904) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 828747003226963980) (lf 15101321437) (lf 15101321437)) (node (lf 3293463) (lf 7969930296323065118788) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 1035945568885194792) (lf 14966579355) (lf 14966579355)) (node (lf 6241787917) (lf 1130525561656688652) (lf 6241787917) (lf 6241787917)) (node (lf 9076870068535266164902) (lf 972881983049498644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375445))) (node (node (node (lf 188423) (lf 10470121500) (lf 188423) (lf 188423)) (node (lf 11068316684945203691532) (lf 9150620988537844842550) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 103367511432038939215151174) (lf 1130517869235929162) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445818464107210014896) (lf 7969885242734605287460) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14026940557) (lf 136348502523976) (lf 14026940557) (lf 14026940557)) (node (lf 1396180759362289702) (lf 128657491050586) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224362949183415074970) (lf 127555697967112) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056413) (lf 114361961480272) (lf 2056413) (lf 2056413))) (node (node (lf 12416360585) (lf 8486457122796149047324) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182341) (lf 9150566962934502342742) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 828759097855049740) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 8191327257303536304202) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 11543199788) (lf 11476967587) (lf 11476967587)) (node (lf 14027448523) (lf 1130511268944838682) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545428901930) (lf 828747003898052630) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3211615)))) (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 15369281669) (lf 8043735273822407524396) (lf 15369281669) (lf 15369281669)) (node (lf 123159329751184) (lf 1130517866820010022) (lf 123159329751184) (lf 123159329751184)) (node (lf 1957999) (lf 1044943975268007958) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 94567060275244) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1008922871206674490) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 6124985639985762959368) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 7969876236634862157862) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 1053965465221333003) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1008922871206674504) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 972891881070067792) (lf 3260675) (lf 3260675))) (node (node (lf 981871590588432522) (lf 1080958476085461032) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120453701) (lf 9150639029324633423974) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 7453376395475658784780) (lf 130307766132901) (lf 130307766132901)) (lf 3359035))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 981884780365168694) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 138001461411888) (lf 14698569923) (lf 14698569923)) (node (lf 1080995317913796814) (lf 127555698114586) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 647199) (lf 1105992) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 1117021358502264890) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930391) (lf 7969669054559328321544) (lf 136904298930391) (lf 136904298930391)) (node (lf 974903) (lf 8191291210914331230250) (lf 974903) (lf 974903))) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 105015575691422) (lf 1117012562409111624) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 7231790286609372577804) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 972891881472720976) (lf 3162383) (lf 3162383))) (node (node (lf 121506572181645) (lf 15301640232) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768067) (lf 1130525561388253192) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407277777095) (lf 7305658332095684329492) (lf 131407277777095) (lf 131407277777095)) (lf 3490121))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 1053937981860438154) (lf 8265096208204882935862) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121510330671253) (lf 138001998397510) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 855780697229885476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695919) (lf 15704342539) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 131955623329876) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 828759097586614280) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956185305) (lf 7969876242132420296752) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1237141) (lf 136349911810076) (lf 1237141) (lf 1237141)) (node (lf 14161633475) (lf 8634040113371674230868) (lf 14161633475) (lf 14161633475)) (node (lf 15101321425) (lf 7674539165976971395084) (lf 15101321425) (lf 15101321425)) (node (lf 3244315) (lf 1044957172494745668) (lf 3244315) (lf 3244315))) (node (node (lf 1302685) (lf 1053962166686400552) (lf 1302685) (lf 1302685)) (node (lf 1495245659191148556) (lf 1130494776001740822) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 136905372803303) (lf 8191237155624174780436) (lf 136905372803303) (lf 136905372803303)) (lf 3359063))) (node (node (node (lf 1237127) (lf 94560953106439) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 14630469690) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653084887) (lf 1130534361910591562) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818463007429755056) (lf 828759099599880230) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1450129) (lf 1117009264881107028) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 126458870415456) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 936853185225162760) (lf 6241869909) (lf 6241869909)) (node (lf 140754267504860) (lf 130854635896942) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1777849) (lf 8043744272225569259548) (lf 1777849) (lf 1777849)) (node (lf 1026937276495052932) (lf 9150639020528540401750) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772459235) (lf 1044931879968833548) (lf 15772459235) (lf 15772459235)) (node (lf 3457321) (lf 8191327260602071187536) (lf 3457321) (lf 3457321))) (node (node (lf 12013854883) (lf 116559775957036) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 130307900137643) (lf 7305658333195195957270) (lf 130307900137643) (lf 130307900137643)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 131956429430928) (lf 1130500274902138922) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856897071) (lf 6494019610548032061466) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3020136461) (lf 963870384875814966) (lf 3020136461) (lf 3020136461)) (node (lf 16040468655) (lf 1035947767908483130) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 7674512142180183867400) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1044943976341749798) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 1080992560946429963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414163272303001626) (lf 1080980466318344264) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690001951) (lf 8191327221019652587528) (lf 53332690001951) (lf 53332690001951)) (node (lf 3482023) (lf 127557845844056) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 4832313384) (lf 33537051025421) (lf 33537051025421)) (node (lf 44535120453641) (lf 1130480481410842632) (lf 44535120453641) (lf 44535120453641)) (node (lf 1044961022799544484) (lf 7969930265536739541004) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 117659958689846) (lf 26940786647049) (lf 26940786647049)) (node (lf 51133264076869) (lf 936845487368699952) (lf 51133264076869) (lf 51133264076869)) (node (lf 1080995317645164718) (lf 999903581216423962) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 14228217940) (lf 1187975) (lf 1187975)) (node (lf 97318457409680) (lf 15033172040) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101272277) (lf 7674539163777948139528) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 882806693846089776) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 85766739279900) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 1035953265466703944) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051161) (lf 7969660049559096819724) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293455) (lf 127557845893208) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 128649974579240) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173398212746) (lf 1130494775330652172) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 128108608413863) (lf 7231916391796985692180) (lf 128108608413863) (lf 128108608413863)) (lf 3375437))) (node (node (node (lf 10000375941) (lf 3441023) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 8265105215404137693238) (lf 26941055131685) (lf 26941055131685)) (node (lf 990909030104334484) (lf 138003206357080) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507057856721) (lf 104465954013220) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288473613) (lf 16644137080) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 125358687682646) (lf 12416491669) (lf 12416491669)) (node (lf 121510733373595) (lf 7969786148149640167432) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531562716496056) (lf 1044943977012838448) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1237129) (lf 1008892084880998428) (lf 1237129) (lf 1237129)) (node (lf 55531042021443) (lf 8634085149367948017748) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101305041) (lf 828753600296828940) (lf 15101305041) (lf 15101305041)) (node (lf 3473693) (lf 7969930297422576746566) (lf 3473693) (lf 3473693))) (node (node (lf 1843357) (lf 1117015860944044072) (lf 1843357) (lf 1843357)) (node (lf 6376005711) (lf 1130517865746268182) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093924) (lf 8191246162823429537812) (lf 136355080093924) (lf 136355080093924)) (lf 3277145))) (node (node (node (lf 40134926016521) (lf 9328721960) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739076749) (lf 15704342586) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 1130534362850115672) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 1044931881713664038) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 1008923970718318603) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 126459138850916) (lf 101717107859607) (lf 101717107859607)) (node (lf 794717) (lf 7453367386077380771848) (lf 794717) (lf 794717)) (node (lf 25636552798) (lf 972885284000301124) (lf 25636552798) (lf 25636552798))) (node (node (lf 50031738724379) (lf 8855419025868775440412) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 936849886958714892) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 8781650092559614853200) (lf 3309867) (lf 3309867))) (node (node (lf 8338730055520019054755) (lf 125355869110316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (node (lf 129207851638955) (lf 882806692101259286) (lf 129207851638955) (lf 129207851638955)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 8634058105779951190060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 1130514568553513002) (lf 6107619411) (lf 6107619411)) (node (lf 110620845065368920025317422) (lf 7969759136447480545306) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 475147) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1035951066443415610) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 8781316786604770230280) (lf 66526426865737) (lf 66526426865737)) (node (lf 958549) (lf 1044953871946547238) (lf 958549) (lf 958549))) (node (node (lf 10537312403) (lf 1116978477548240924) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 1026938369496236104) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 5534689831825006821388) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 891820491110137924) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 128649974464552) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933166948361) (lf 1130496974085505032) (lf 48933166948361) (lf 48933166948361)) (node (lf 65428391780423) (lf 1071984264059142156) (lf 65428391780423) (lf 65428391780423)) (lf 3195205))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 126456051843126) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726248130400632852) (lf 1130534360165761072) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 202317723713616) (lf 1044949473094664218) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1302667) (lf 14630469643) (lf 1302667) (lf 1302667)) (node (lf 131953275027600) (lf 16107044936) (lf 131953275027600) (lf 131953275027600)) (node (lf 1794139) (lf 7674584199774221926408) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 999900284157935664) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 116558702215196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6644392003) (lf 1053968763756265544) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457348688) (lf 855766401967898636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162391) (lf 8191246189211708604484) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 1035944469373550632) (lf 1564831) (lf 1564831)) (node (lf 6241787979) (lf 104463000838156) (lf 6241787979) (lf 6241787979)) (node (lf 9076870068535266394310) (lf 936849887495585812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 1130514570432561222) (lf 52232775720983) (lf 52232775720983)) (node (lf 141303419314353) (lf 882809991575666724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436219409) (lf 123154362794056) (lf 5436219409) (lf 5436219409)) (node (lf 11946721428) (lf 136353804124246) (lf 11946721428) (lf 11946721428)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907)) (node (lf 761917) (lf 8191327243009885143088) (lf 761917) (lf 761917))) (node (node (lf 14564139159) (lf 7896161312436369653788) (lf 14564139159) (lf 14564139159)) (node (lf 6778691653) (lf 8265123247394833252438) (lf 6778691653) (lf 6778691653)) (node (lf 17248821457) (lf 828755799320117260) (lf 17248821457) (lf 17248821457)) (node (lf 3227941) (lf 1044953874094030918) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 1117019159478976552) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 1130496975293464602) (lf 7449731147) (lf 7449731147)) (node (lf 61030076801067) (lf 1044949472692011028) (lf 61030076801067) (lf 61030076801067)) (lf 3473755))) (node (node (node (lf 9740205152083120300038) (lf 126452897726504) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062944631225090188) (lf 117653516124218) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116066455) (lf 6493884492663606050824) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1117010364392734806) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 128658296356966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761885) (lf 1044942874816839688) (lf 761885) (lf 761885)) (node (lf 17248952545) (lf 972886383511928902) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897410068490) (lf 9150611967044938924060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768159698950) (lf 8855491117547673960538) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 882809989965053964) (lf 1876069) (lf 1876069)) (lf 3522861)) (node (node (lf 88255274378863047984037892) (lf 136350985551916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6510223433) (lf 1130496976098770982) (lf 6510223433) (lf 6510223433)) (node (lf 9224435015574619766954) (lf 999900282413105174) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3457381))))) (node (node (node (node (node (lf 90117) (lf 3391851) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 1053936877918814252) (lf 11611185285) (lf 11611185285)) (node (lf 132506252353743) (lf 1130511269750145062) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177957) (lf 7969876227838769135638) (lf 16175177957) (lf 16175177957))) (node (node (lf 352267) (lf 136348502523944) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 128649974579258) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 7674476113383164837896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 136355548954736) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 1044943974328483848) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 972888582535184458) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 981879282806915112) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035945575395639430) (lf 9150666047623862812768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474425541) (lf 999903580276899852) (lf 128108474425541) (lf 128108474425541)) (lf 3408183))) (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 9150638997438796218412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 1130534359763107882) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 909828290133966874) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 128652189450298) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 1080990361923141690) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509781) (lf 7305586267904576503816) (lf 123709622509781) (lf 123709622509781)) (node (lf 8121147447) (lf 882806693443436586) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220741) (lf 100066027552796) (lf 1220741) (lf 1220741)) (node (lf 12819284126) (lf 1035947767908483144) (lf 12819284126) (lf 12819284126)) (node (lf 1008928926708973774) (lf 6493920523659648335884) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195149) (lf 999907981678854214) (lf 3195149) (lf 3195149))) (node (node (lf 10537312397) (lf 14362001448) (lf 10537312397) (lf 10537312397)) (node (lf 99740291233317385788735498) (lf 1130514566271811592) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643271) (lf 7674584206371291693076) (lf 128108608643271) (lf 128108608643271)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 1008906378532159542) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510599237829) (lf 16846225592) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107185) (lf 855777398694952996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695879) (lf 15301640203) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 125358553464916) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625000986) (lf 7674593206973476683784) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 206716307161204) (lf 1071961176730878000) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14429905047) (lf 126454307012636) (lf 14429905047) (lf 14429905047)) (node (lf 13624729795) (lf 1117024657037197384) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 855768600991186956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326231) (lf 1044949475913236548) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1117010363385823272) (lf 12819095703) (lf 12819095703)) (node (lf 1495245659191197764) (lf 1130534357749841932) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 9076870067985174806694) (lf 7305793440084505690132) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 319495) (lf 963856091224653852) (lf 319495) (lf 319495)) (node (lf 11068316686594672459788) (lf 589882) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 103367511405016791359471638) (lf 1130522267282505802) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8892402629997261095088) (lf 7969930278730879074340) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1187977) (lf 963886877550231636) (lf 1187977) (lf 1187977)) (node (lf 1396180759362289686) (lf 131956025983066) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956382669815962) (lf 1071957875511640072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105581) (lf 118760007991384) (lf 2105581) (lf 2105581))) (node (node (lf 14564139157) (lf 8634031075386093895708) (lf 14564139157) (lf 14564139157)) (node (lf 125358554259650) (lf 8634085150467459645526) (lf 125358554259650) (lf 125358554259650)) (node (lf 6778806339) (lf 855780695619272716) (lf 6778806339) (lf 6778806339)) (node (lf 3260711) (lf 1044953874362466378) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 94562832302124) (lf 12013838499) (lf 12013838499)) (node (lf 14027448519) (lf 1130512368456482842) (lf 14027448519) (lf 14027448519)) (node (lf 1630361895557480490) (lf 855768601662275606) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3244383)))) (node (node (node (node (lf 155659) (lf 3162479) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 131955422773392) (lf 1130522264866586662) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129856929895) (lf 7969930271034297679894) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 94567328710700) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1117009263874179130) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 828743704423596040) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 7674737338654227218470) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1080987063388209163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064422427) (lf 1026937269984591944) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034775) (lf 8191291192222633558024) (lf 53332690034775) (lf 53332690034775)) (node (lf 3285391) (lf 999913478834339920) (lf 3285391) (lf 3285391))) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474179749) (lf 7674737324360576057356) (lf 128108474179749) (lf 128108474179749)) (lf 3391803))) (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1116992771199549494) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698569875) (lf 1130511270421233712) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317913796782) (lf 909831588668850202) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647215) (lf 589835) (lf 647215) (lf 647215)) (node (lf 11216124826914795094032) (lf 14227767368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 8191029983444245594120) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 8781587021274110623786) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 1035951066443415624) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 7305577262904345001996) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211535) (lf 127557309022288) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 16107044904) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212802) (lf 666609718516678668) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407277777063) (lf 7674593213570546450452) (lf 131407277777063) (lf 131407277777063)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 1053936882281627786) (lf 8486457137089800208438) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990910679573217476) (lf 138002266832970) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363537) (lf 7305703376888051138596) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7600842271574581133446) (lf 15704612970) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 136353669906516) (lf 12416606373) (lf 12416606373)) (node (lf 122610379350219) (lf 7231916385199915925512) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153058410315186392) (lf 7674737344151785357360) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10134659209) (lf 954848888547246108) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 9150548947436481200212) (lf 15235375299) (lf 15235375299)) (node (lf 17248821471) (lf 8781343810401557757964) (lf 17248821471) (lf 17248821471)) (node (lf 3277083) (lf 7674755370644922777670) (lf 3277083) (lf 3277083))) (node (node (lf 15100797085) (lf 1080983764853276712) (lf 15100797085) (lf 15100797085)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (node (lf 136905372803301) (lf 1044942875622146068) (lf 136905372803301) (lf 136905372803301)) (lf 3424599))) (node (node (node (lf 1368199) (lf 94560953106443) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 15033172026) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 1130525566220091472) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 7305703377987562766374) (lf 974965) (lf 974965))) (node (node (lf 1712273) (lf 981902375571374166) (lf 1712273) (lf 1712273)) (node (lf 105015777091751) (lf 128657893703776) (lf 105015777091751) (lf 105015777091751)) (node (lf 761947) (lf 972881982244192264) (lf 761947) (lf 761947)) (node (lf 7986864223) (lf 891820490707484740) (lf 7986864223) (lf 7986864223))) (node (node (lf 14564139145) (lf 8855401011470265925660) (lf 14564139145) (lf 14564139145)) (node (lf 125358554259588) (lf 8412724223781565628506) (lf 125358554259588) (lf 125358554259588)) (node (lf 15369789635) (lf 104465953816588) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 1044953874765119568) (lf 3162411) (lf 3162411))) (node (node (lf 15235080355) (lf 117659287601196) (lf 15235080355) (lf 15235080355)) (node (lf 14966972619) (lf 138004279803930) (lf 14966972619) (lf 14966972619)) (node (lf 131407411962059) (lf 828759098526138390) (lf 131407411962059) (lf 131407411962059)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 8855401020266358947884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 138001058709546) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 828755800259641370) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 1008906381149601846) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1053962166686400570) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 7969660047360073564168) (lf 66526426882121) (lf 66526426882121)) (node (lf 1126035161941164210) (lf 7969903258232626429990) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1243039678052057092) (lf 10469310492) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1414163272302936090) (lf 1117009263874179144) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6510338079) (lf 1044953869933281288) (lf 6510338079) (lf 6510338079)) (node (lf 3514795) (lf 127558248497246) (lf 3514795) (lf 3514795))) (node (node (lf 33537050976269) (lf 119852807700520) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964745) (lf 1130485978969063432) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062975421309026468) (lf 8781587004781436207116) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 1333091880732508196) (lf 119858981978166) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51133264076821) (lf 1130517867491098672) (lf 51133264076821) (lf 51133264076821)) (node (lf 1076488969238724782) (lf 7674728324857902694426) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302673) (lf 14362402902) (lf 1302673) (lf 1302673)) (node (lf 131953275027628) (lf 15301640264) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (node (lf 16712130775) (lf 891813893100847152) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256632915856606773254) (lf 1008892084880883740) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5570617411) (lf 1053967664244621384) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326223) (lf 127558248546398) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 136347495497768) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173196812426) (lf 1130496974353940492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 127008828350631) (lf 7305703368091958116372) (lf 127008828350631) (lf 127008828350631)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 3473791) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 8412679167994082541622) (lf 33538393350187) (lf 33538393350187)) (node (lf 990910679573102740) (lf 138003609010270) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507057856689) (lf 891813892295540772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5435957261) (lf 116557561364552) (lf 5435957261) (lf 5435957261)) (node (lf 12349489316) (lf 126458199326806) (lf 12349489316) (lf 12349489316)) (node (lf 122610245066955) (lf 1044931879700398088) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153058409375531192) (lf 7969903263730184568880) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1515671) (lf 1026906483658915868) (lf 1515671) (lf 1515671)) (node (lf 5704851525) (lf 9150593983432754987092) (lf 5704851525) (lf 5704851525)) (node (lf 141302345441489) (lf 855775198061051916) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522845) (lf 8191291226307494019142) (lf 3522845) (lf 3522845))) (node (node (lf 1843345) (lf 1117018059967332392) (lf 1843345) (lf 1843345)) (node (lf 7449747535) (lf 1130525562327777302) (lf 7449747535) (lf 7449747535)) (node (lf 136355549880550) (lf 1044943975133790228) (lf 136355549880550) (lf 136355549880550)) (lf 3359067))) (node (node (node (lf 9740061023700435124228) (lf 117656804573224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 792728653582860428) (lf 16107044922) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068487) (lf 138004280361054) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 104465954029606) (lf 974931) (lf 974931))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 128658162139236) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 7674728314962298044424) (lf 6510321693) (lf 6510321693)) (node (lf 25636487262) (lf 127556503666756) (lf 25636487262) (lf 25636487262))) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 8634112174264247173210) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 972878683977744396) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 1044957173836922968) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 126455380754476) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (node (lf 9224444023324234498250) (lf 891813891356016662) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375461)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 100617059360931) (lf 9150566939844758159404) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430150867) (lf 1130517867088445482) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090855) (lf 8191120065332397817882) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 702640716170477700) (lf 1138746) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 1053965465221333050) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 5682272789415183171592) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023543) (lf 828759099868315690) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 1053959967663112264) (lf 4094124061) (lf 4094124061)) (node (lf 123710025195735) (lf 5682263784414951669772) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 936856487383924804) (lf 3227913) (lf 3227913))) (node (node (lf 10537361557) (lf 131948912001064) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (lf 3162439))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 128655075131446) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726246480931749908) (lf 12752191605) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 202317723713584) (lf 828753601907441700) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433739) (lf 14630871130) (lf 1433739) (lf 1433739)) (node (lf 131953275011216) (lf 16643981384) (lf 131953275011216) (lf 131953275011216)) (node (lf 52233044189211) (lf 1044925282630533128) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577650871) (lf 127555698294832) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 1080990361923141704) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 7305586270103599759372) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211543) (lf 1044943978355015748) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 1117009263874179112) (lf 1826975) (lf 1826975)) (node (lf 5436432397) (lf 138001461116940) (lf 5436432397) (lf 5436432397)) (node (lf 9076870068535266394278) (lf 972878684514615316) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244369))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350157) (lf 8855419040162426601526) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 1130517868967493702) (lf 48934106488855) (lf 48934106488855)) (node (lf 132506789224625) (lf 972881984123240484) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731940489) (lf 125353654517832) (lf 9731940489) (lf 9731940489)) (node (lf 12349374612) (lf 123159932829786) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675210) (lf 936849886690279432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208914994659388) (lf 1044953872617635888) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1220745) (lf 8043735265026314502172) (lf 1220745) (lf 1220745)) (node (lf 55531042021381) (lf 8412697199984778100822) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397716005191888) (lf 855777397084340236) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309861) (lf 1044957172628963398) (lf 3309861) (lf 3309861))) (node (node (lf 2885984291) (lf 1080992560946429992) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 1130500273828397082) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 8191327227616722354196) (lf 61030076604459) (lf 61030076604459)) (lf 3490139))) (node (node (node (lf 79174032212100) (lf 126450682626059) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 119852807815226) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 828739306377019400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 131956831289446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 7453376393276635529224) (lf 15101305051) (lf 15101305051)) (node (lf 141303889133792) (lf 999907981276201030) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 120407194837147) (lf 9150620974244193681436) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023044291) (lf 9150639022727563657306) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603345245797105732) (lf 891817189219811340) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3178801)) (node (node (lf 10773348923200854310916) (lf 954857684640268332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965257) (lf 1130500274633703462) (lf 7583965257) (lf 7583965257)) (node (lf 9224444022773874507946) (lf 127555698081814) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1116987273641525292) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353681) (lf 1130512369261789222) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 11543085067) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 131948912115770) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 7969624018563054534664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 972881984257458214) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 963886874261880904) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 7674755336560062316552) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 999910180299456586) (lf 3227907) (lf 3227907))) (node (node (lf 981871590655615114) (lf 1035922479140667432) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1035945575865442438) (lf 9150621013826612281444) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474425509) (lf 1071961174314958860) (lf 128108474425509) (lf 128108474425509)) (lf 3424567))) (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 12214288438) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 138001058758704) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 936849887898239002) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 136348770959418) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 1117019159478976570) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043093) (lf 7453160220494521352200) (lf 136903762043093) (lf 136903762043093)) (node (lf 974951) (lf 999900283755282474) (lf 974951) (lf 974951))) (node (node (lf 14295408773) (lf 7822239228152575868956) (lf 14295408773) (lf 14295408773)) (node (lf 12819218590) (lf 1053962166686400584) (lf 12819218590) (lf 12819218590)) (node (lf 8265145767599913156766) (lf 828743704692031500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244301) (lf 127556637933638) (lf 3244301) (lf 3244301))) (node (node (lf 14832345237) (lf 14630469672) (lf 14832345237) (lf 14832345237)) (node (lf 120410416439491) (lf 1130517864806744072) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608643239) (lf 828753600833699860) (lf 128108608643239) (lf 128108608643239)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (node (lf 783720904639398026) (lf 1026920777310076982) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510599237781) (lf 138004682702958) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 7969759141945038684196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 126458065109076) (lf 1466515) (lf 1466515)) (node (lf 12765570287955624935450) (lf 7969741112153366380552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1693419988264583256) (lf 7305793455477668479024) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782145171) (lf 128653330300956) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161600707) (lf 8265105231896812109908) (lf 14161600707) (lf 14161600707)) (node (lf 15101321433) (lf 7305604284502109274124) (lf 15101321433) (lf 15101321433)) (node (lf 3162395) (lf 8191327254005001420868) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 1008926169741606952) (lf 14966579351) (lf 14966579351)) (node (lf 1495245659191197708) (lf 1130496974890811412) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 132506789404901) (lf 7674728321559367811092) (lf 132506789404901) (lf 132506789404901)) (lf 3424597))) (node (node (node (lf 581639) (lf 1008892087498440732) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 14227767354) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441748167) (lf 1130525565817438282) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107209818288) (lf 8191327236412815376420) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456905) (lf 981901276059746388) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 136354072559706) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810525) (lf 882809989696618504) (lf 1810525) (lf 1810525)) (node (lf 2105565) (lf 122058542874718) (lf 2105565) (lf 2105565))) (node (node (lf 1515657) (lf 8855392004271011168284) (lf 1515657) (lf 1515657)) (node (lf 116561454579844) (lf 9150593984532266614870) (lf 116561454579844) (lf 116561454579844)) (node (lf 7181492323) (lf 7231916387398939181068) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8781623067663315697738) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 1116987273641410604) (lf 15235063971) (lf 15235063971)) (node (lf 14966989007) (lf 1130514567479771162) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 7305649325995941199894) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3211631) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 8634031084182186917932) (lf 1368103) (lf 1368103)) (node (lf 1080987069898670224) (lf 1130525563401519142) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211051) (lf 1044953870872805398) (lf 7584211051) (lf 7584211051))) (node (node (lf 1663115) (lf 12214255627) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1117010363385823290) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 7231790284410349322248) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 7969885243834116915238) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 1035944469373550664) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338139) (lf 1044949471886704648) (lf 6510338139) (lf 6510338139)) (node (lf 3318163) (lf 127557308973136) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 1116992771199516712) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 9150666053121420951658) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040516) (lf 7969885229540465754124) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440955))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 12214403126) (lf 22542605918217) (lf 22542605918217)) (node (lf 8043744303020015894674) (lf 1130512369932877872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 936853186433122330) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 1138760) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 14362001480) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 1044917586049024008) (lf 16711885015) (lf 16711885015)) (node (lf 7986798647) (lf 1044957170749915178) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295474325) (lf 9150404801462079504412) (lf 14295474325) (lf 14295474325)) (node (lf 4765294659) (lf 1053965465221333064) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 7453151215494289850380) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244303) (lf 1071971073275052112) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 16643981352) (lf 1302559) (lf 1302559)) (node (lf 981897982089117834) (lf 1130484879725854732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 135805324288199) (lf 828759098391920660) (lf 135805324288199) (lf 135805324288199)) (lf 3195211))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981793255562) (lf 9150539923744552026166) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 990910679573217428) (lf 138002669486160) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 141303419363505) (lf 7969786163542802956324) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187857) (lf 16107044875) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 119861129461846) (lf 12416606357) (lf 12416606357)) (node (lf 122610379350171) (lf 7305703361494888349704) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153058410315186360) (lf 7969885249331675054128) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416376981) (lf 963856087936204828) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 8265123246295321624660) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 855774098549407756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 7969903275824812474438) (lf 3375389) (lf 3375389))) (node (node (lf 1843359) (lf 1117012562409111592) (lf 1843359) (lf 1843359)) (node (lf 5436465227) (lf 1130500273559961622) (lf 5436465227) (lf 5436465227)) (node (lf 1117024664621465828) (lf 7674737328758622568468) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490135))) (node (node (node (lf 1630343) (lf 327691) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 15301640250) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 138004280246352) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 7674638259462424887334) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 981902372551442443) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241869853) (lf 127556100620296) (lf 6241869853) (lf 6241869853)) (node (lf 210014640652382) (lf 909834889216999492) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1630279) (lf 8634085152666482901082) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 8781623070961850581072) (lf 3195179) (lf 3195179))) (node (node (lf 12013887651) (lf 119858310889516) (lf 12013887651) (lf 12013887651)) (node (lf 16040714443) (lf 1130534358689366042) (lf 16040714443) (lf 16040714443)) (node (lf 131407411962027) (lf 7305703369191469744150) (lf 131407411962027) (lf 131407411962027)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 8265123224305089069100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 138001461362730) (lf 5839167571) (lf 5839167571)) (node (lf 7449960551) (lf 855777398023864346) (lf 7449960551) (lf 7449960551))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1080983764853276730) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 8191020976244990836744) (lf 53332287332425) (lf 53332287332425)) (node (lf 991349) (lf 7969930279830390702118) (lf 991349) (lf 991349))) (node (node (lf 1220755) (lf 981870486713860124) (lf 1220755) (lf 1220755)) (node (lf 11584825526706189451290) (lf 981902372551442504) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087639) (lf 8781623031379431981064) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 123151745237032) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933703852101) (lf 1130493675550572552) (lf 48933703852101) (lf 48933703852101)) (node (lf 1062977070777794724) (lf 1044953870201716748) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 123157516910646) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972254741) (lf 1130525564072607792) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 7674755346455666966554) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 14362001419) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 15435874376) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 828752500516749320) (lf 16711950553) (lf 16711950553)) (node (lf 16712130743) (lf 936849889374634032) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777031044682629126) (lf 1116978477548388380) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6644359235) (lf 1080989262411497544) (lf 6644359235) (lf 6644359235)) (node (lf 12986944728738600517712) (lf 1044916486805815308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178773) (lf 7674737355146901635140) (lf 3178773) (lf 3178773))) (node (node (lf 1302683) (lf 963886874261880872) (lf 1302683) (lf 1302683)) (node (lf 8634058124478159274122) (lf 792710508083281932) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143297191) (lf 104465953882132) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 9150548930943806783542) (lf 26941055131661) (lf 26941055131661)) (node (lf 1761367) (lf 16846225598) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 936849888569327652) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473609) (lf 117656804573256) (lf 3288473609) (lf 3288473609)) (node (lf 12349489300) (lf 128657222615126) (lf 12349489300) (lf 12349489300)) (node (lf 122610245066907) (lf 104465953783816) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056427) (lf 7969930285327948841008) (lf 2056427) (lf 2056427))) (node (node (lf 1777815) (lf 1035913683047874588) (lf 1777815) (lf 1777815)) (node (lf 6778593349) (lf 9150611997831264501844) (lf 6778593349) (lf 6778593349)) (node (lf 15101272273) (lf 7453232280287582666764) (lf 15101272273) (lf 15101272273)) (node (lf 3178789) (lf 1044949476047454278) (lf 3178789) (lf 3178789))) (node (node (lf 123155906789520) (lf 1053968763756265512) (lf 123155906789520) (lf 123155906789520)) (node (lf 5302214727) (lf 138004279771158) (lf 5302214727) (lf 5302214727)) (node (lf 136355549880548) (lf 7969930269934786052116) (lf 136355549880548) (lf 136355549880548)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 119855827861544) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907620) (lf 16643981370) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976533143) (lf 1130534363252768862) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 1080981567373705302) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (node (lf 761941) (lf 7969876220142187741192) (lf 761941) (lf 761941)) (node (lf 17249018097) (lf 1071964475802632260) (lf 17249018097) (lf 17249018097))) (node (node (lf 85231410240267290920763402) (lf 8412724189696705167388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821732469624815622) (lf 8855473103149164445786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442819) (lf 127555697999884) (lf 15772442819) (lf 15772442819)) (node (lf 3391789) (lf 8781650096957661364312) (lf 3391789) (lf 3391789))) (node (node (lf 55528357437477) (lf 128654404042796) (lf 55528357437477) (lf 55528357437477)) (node (lf 8781650092566125297862) (lf 138001461313572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234498218) (lf 936849887629803542) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698586323) (lf 1130522265135022122) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090831) (lf 1044928582373425178) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 116557561364538) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 1117015860944044090) (lf 16040583343) (lf 16040583343)) (node (lf 12691792317210438565960) (lf 6124994647185017716744) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 991351) (lf 855780697632538666) (lf 991351) (lf 991351))) (node (node (lf 14295408787) (lf 774704902646890524) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 1117010363385823304) (lf 4094009373) (lf 4094009373)) (node (lf 123710025195727) (lf 6051198665889813790732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 972885284402954308) (lf 3260681) (lf 3260681))) (node (node (lf 10537361549) (lf 136347495383080) (lf 10537361549) (lf 10537361549)) (node (lf 12101460473106039095364) (lf 138001058430984) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13208400242012121219142) (lf 7231799298206673846292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211591))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 136351656640566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 16845881528) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792661942320) (lf 7305658340891777351716) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 15033491552) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 828753600028393480) (lf 51133398212635) (lf 51133398212635)) (node (lf 1117028512710705334) (lf 1071957878195994672) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12282159251) (lf 119857237147676) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 1117019159478976584) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323098192) (lf 6125012663782550487052) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227927) (lf 7674755369545411149892) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 981902372551442472) (lf 10671579287) (lf 10671579287)) (node (lf 5033730061) (lf 1130514566540247052) (lf 5033730061) (lf 5033730061)) (node (lf 8781695141208057757862) (lf 127555698065428) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260753))) (node (node (node (lf 1105927) (lf 85771235573788) (lf 1105927) (lf 1105927)) (node (lf 11068316686594672508964) (lf 9150566945342316298294) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 52232641372183) (lf 1130525565549002822) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419117745) (lf 7969876235535350530084) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187981) (lf 128651921014856) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 972878683709308936) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 107764891713604) (lf 2105595) (lf 2105595))) (node (node (lf 1515669) (lf 8265096193911231774748) (lf 1515669) (lf 1515669)) (node (lf 97926681115941660810297348) (lf 8634058128869695373398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859683) (lf 7453250294686092181516) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 8191291228506517274698) (lf 3162407) (lf 3162407))) (node (node (lf 2886000675) (lf 1117021358502264872) (lf 2886000675) (lf 2886000675)) (node (lf 7449731143) (lf 138001058578458) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545429098570) (lf 1044953870738587668) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539291))) (node (node (node (lf 1138699) (lf 126453166161960) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 123151745351738) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 7231754255613330292744) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13651122103079349665842) (lf 972878685722574886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 136354877866086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853205) (lf 7674737322161552801800) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 127556637884486) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 94561892663336) (lf 120407060603027) (lf 120407060603027)) (node (lf 127008023109831) (lf 9150666044325327929434) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603345245797105700) (lf 909831587729326092) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3244337)) (node (node (lf 11611185315) (lf 981879282807144492) (lf 11611185315) (lf 11611185315)) (node (lf 7584096337) (lf 101166210785318) (lf 7584096337) (lf 7584096337)) (node (lf 16175177963) (lf 891817189890899990) (lf 16175177963) (lf 16175177963)) (lf 3359079))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 7896161321232462676012) (lf 125905692565637) (lf 125905692565637)) (node (lf 131956429430990) (lf 1130514568285077542) (lf 131956429430990) (lf 131956429430990)) (node (lf 15906676909) (lf 7969885235038023893014) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 11543863340) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 136347495497786) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 5534689829625983565832) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 7674728331454972461094) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 981901273039798344) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 7969903241739952013320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3252619) (lf 127556906319946) (lf 3252619) (lf 3252619))) (node (node (lf 981870491076804746) (lf 1053936877918584872) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8486466157489704943750) (lf 8855491124144743727206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 7969876222341210996748) (lf 125909316706469) (lf 125909316706469)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652230) (lf 100060390441014) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 104465416757296) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 999900282681540634) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385055) (lf 589831) (lf 385055) (lf 385055)) (node (lf 91882494582086001678942224) (lf 1080992560946430010) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384981) (lf 7674521149379438624776) (lf 14564384981) (lf 14564384981)) (node (lf 974935) (lf 1071957877793341482) (lf 974935) (lf 974935))) (node (node (lf 1745045) (lf 8043600157037493141532) (lf 1745045) (lf 1745045)) (node (lf 105015575691422) (lf 1080983764853276744) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708973726) (lf 855765302456254476) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3260685) (lf 972888582937837642) (lf 3260685) (lf 3260685))) (node (node (lf 14832345229) (lf 15033172008) (lf 14832345229) (lf 14832345229)) (node (lf 129207314800843) (lf 1130522262853320712) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805726957799) (lf 7231871355800711905300) (lf 135805726957799) (lf 135805726957799)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1116992771199664182) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307415701) (lf 138001864179780) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 828759099465662500) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 128657088397396) (lf 12282388643) (lf 12282388643)) (node (lf 12765561280206010400794) (lf 1044926382142177288) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 206716307144792) (lf 7674728336952530599984) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 8412679184486756958292) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 7453178237092054122508) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195163) (lf 1044953873959813188) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 1035947767908483112) (lf 14966841503) (lf 14966841503)) (node (lf 1495245658788495372) (lf 138001461182484) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 136904835916005) (lf 7969876226739257507860) (lf 136904835916005) (lf 136904835916005)) (lf 3490133))) (node (node (node (lf 1122439) (lf 1116978478823964700) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 14362001466) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881991) (lf 138004280197194) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464106941382832) (lf 828755801064947750) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14026940553) (lf 1008922873824018516) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 125359358771296) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510321755) (lf 891817188951375880) (lf 6510321755) (lf 6510321755)) (node (lf 1941725) (lf 15570813112) (lf 1941725) (lf 1941725))) (node (node (lf 1777801) (lf 9150539909450900865052) (lf 1777801) (lf 1777801)) (node (lf 125357547602052) (lf 9150621006130030886998) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 1044957172897398858) (lf 3326247) (lf 3326247))) (node (node (lf 11476983971) (lf 11543314476) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 1130517866014703642) (lf 16040730831) (lf 16040730831)) (node (lf 131407546245323) (lf 828753600967917590) (lf 131407546245323) (lf 131407546245323)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3244399) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 8855392013067104190508) (lf 30239724216359) (lf 30239724216359)) (node (lf 1080987069898670224) (lf 1130534359494672422) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211047) (lf 828753601236353050) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 100060390408199) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1008926169741606970) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 7305577260705321746440) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 8191246172719034187814) (lf 1859763) (lf 1859763))) (node (node (lf 1243008891726479364) (lf 1080989262411497483) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1414163272303001642) (lf 1053958868151468104) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 6510338135) (lf 8781587002582412951560) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 999917876880851032) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025429) (lf 475176) (lf 33537051025429) (lf 33537051025429)) (node (lf 48933703852103) (lf 16845881461) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062977070778040484) (lf 8781559983183671934988) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473723))) (node (node (node (lf 1335443) (lf 3424633) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 116560447045686) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 1130514568956166192) (lf 1744981) (lf 1744981)) (node (lf 1080995317913600174) (lf 972881983452151834) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187979) (lf 14227767307) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 14630469704) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 7305604282303086018568) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986667575) (lf 104465954111536) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295408773) (lf 10469457948) (lf 14295408773) (lf 14295408773)) (node (lf 5033730115) (lf 1117015860944044104) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 999917877283504216) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 126450682888232) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576127045770) (lf 1130488178260787212) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805324288167) (lf 855780696156143636) (lf 135805324288167) (lf 135805324288167)) (lf 3244363))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 8043744286519220420662) (lf 1417261) (lf 1417261)) (node (lf 972894631594852500) (lf 118760007442520) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507191877809) (lf 1044931881579446308) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140957193) (lf 16643981323) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 123159664394326) (lf 12013838485) (lf 12013838485)) (node (lf 121510733439179) (lf 7674638242969750470664) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315055288) (lf 8191246178216592326704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14563860629) (lf 981870486714122268) (lf 14563860629) (lf 14563860629)) (node (lf 55530236715075) (lf 9150566961834990714964) (lf 55530236715075) (lf 55530236715075)) (node (lf 15101305049) (lf 7969732107153134878732) (lf 15101305049) (lf 15101305049)) (node (lf 3440925) (lf 1044946177512521798) (lf 3440925) (lf 3440925))) (node (node (lf 1286289) (lf 1035951066443415592) (lf 1286289) (lf 1286289)) (node (lf 5436465223) (lf 138001461198870) (lf 5436465223) (lf 5436465223)) (node (lf 131957033582820) (lf 7969885233938512265236) (lf 131957033582820) (lf 131957033582820)) (lf 3178841))) (node (node (node (lf 1122313) (lf 9060286504) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 15435874362) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 1130534362313244752) (lf 122609976631495) (lf 122609976631495)) (node (lf 958515) (lf 7969786164642314584102) (lf 958515) (lf 958515))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 136354475212896) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 7305793433487435923464) (lf 6510321749) (lf 6510321749)) (node (lf 25636552814) (lf 936856486981271620) (lf 25636552814) (lf 25636552814))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 8855446081551400173658) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 909828289194442764) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 1044957173300052048) (lf 3244331) (lf 3244331))) (node (node (lf 15235113123) (lf 123156845821996) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 1130494776941264932) (lf 14966972615) (lf 14966972615)) (node (lf 131407411765419) (lf 104465953898518) (lf 131407411765419) (lf 131407411765419)) (lf 3490145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8486484153190006341676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 1130512369530224682) (lf 6107603027) (lf 6107603027)) (node (lf 7449960527) (lf 7674611231267590848538) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293049477) (lf 1116992772475125814) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 1117012562409111610) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1044916486537379848) (lf 66526963769429) (lf 66526963769429)) (node (lf 958565) (lf 8191327237512327004198) (lf 958565) (lf 958565))) (node (node (lf 14295408787) (lf 1080949679992406044) (lf 14295408787) (lf 14295408787)) (node (lf 1414162721943142426) (lf 1008923970718318664) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087583) (lf 1044957168468213768) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 130857454469230) (lf 3178761) (lf 3178761))) (node (node (lf 10478164998020038606860) (lf 126450682773544) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 1130494775062216712) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8781623033578455236620) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632900) (lf 138004279984176) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856716849) (lf 7969930273233320935450) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 14362435670) (lf 1695889) (lf 1695889)) (node (lf 1080961229026328720) (lf 15704342600) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1117015867454570708) (lf 7305649318299359805448) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781975) (lf 972878686393663536) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238822162438) (lf 10469572636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 5570650179) (lf 1117018059967332424) (lf 5570650179) (lf 5570650179)) (node (lf 1585320401457348696) (lf 8781316788803793485836) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195157) (lf 7969885260326791331908) (lf 3195157) (lf 3195157))) (node (node (lf 1302679) (lf 1008922871206674472) (lf 1302679) (lf 1302679)) (node (lf 5436432453) (lf 1130500272888872972) (lf 5436432453) (lf 5436432453)) (node (lf 135805189808295) (lf 891813891221798932) (lf 135805189808295) (lf 135805189808295)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 3539327) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 8265123229802647207990) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 138004682752110) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419314385) (lf 127555698196516) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435957257) (lf 119855827861576) (lf 5435957257) (lf 5435957257)) (node (lf 101167016476820) (lf 131955757547606) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245001371) (lf 882806691161735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056411) (lf 1044949474571059248) (lf 2056411) (lf 2056411))) (node (node (lf 12416376969) (lf 1116978477548503068) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 9150621005030519259220) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821465) (lf 7969741114352389636108) (lf 17248821465) (lf 17248821465)) (node (lf 3195173) (lf 8191327255104513048646) (lf 3195173) (lf 3195173))) (node (node (lf 1335331) (lf 1080990361923141672) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 1130494776270176282) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 8191291198819703324692) (lf 1925227) (lf 1925227)) (lf 3440987))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794024) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 116553870278714) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804653068439) (lf 5460866824533992112136) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 1080981565829988363) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322663) (lf 136354743648356) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820701) (lf 8191237149027105013768) (lf 6241820701) (lf 6241820701)) (node (lf 17249018081) (lf 936857586492899398) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590831888008332066826) (lf 9150593952646429409308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768226848774) (lf 9150621008329054142554) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442787) (lf 1071957875780075532) (lf 15772442787) (lf 15772442787)) (node (lf 3457325) (lf 1071984269562069086) (lf 3457325) (lf 3457325))) (node (node (lf 10773096719422698307588) (lf 131952938975276) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1712209) (lf 1130534359360454692) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 972878684648833046) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 9150620983040286703660) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916739) (lf 1130525563669954602) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090799) (lf 8781415875692177211418) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907479523466) (lf 119856096297018) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715651750) (lf 1117018059967332410) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691900403601495457864) (lf 828744803935240200) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147495) (lf 7969786166841337839658) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286293) (lf 8043555121041219354652) (lf 1286293) (lf 1286293)) (node (lf 105015575691422) (lf 1008926169741606984) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 6124985642184786214924) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293449) (lf 936857586895552582) (lf 3293449) (lf 3293449))) (node (node (lf 14832345243) (lf 589864) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 138001461084168) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 7674539170375017906196) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 954863182198407222) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530437) (lf 138002266783818) (lf 119311307530437) (lf 119311307530437)) (node (lf 202317723467824) (lf 7969741127546529169444) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 15033171979) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 119860995244116) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 7231871349203642138632) (lf 52232909840411) (lf 52232909840411)) (node (lf 2039929) (lf 882809992380973104) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 123155772080156) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 1080992560946430024) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 6272586616372495335436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 7969903274725300846660) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 1008923970718318632) (lf 12819095707) (lf 12819095707)) (node (lf 5436383245) (lf 1130517865075179532) (lf 5436383245) (lf 5436383245)) (node (lf 9076843046387410583718) (lf 882809990501924884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342673))) (node (node (node (lf 73735) (lf 10469212171) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 9150593966940080570422) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107210014928) (lf 7674737337554715590692) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11879456909) (lf 128652189450312) (lf 11879456909) (lf 11879456909)) (node (lf 30239992635415) (lf 126458467762266) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 999900281473581064) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056429) (lf 108864403341382) (lf 2056429) (lf 2056429))) (node (node (lf 1777813) (lf 8412670146501176623132) (lf 1777813) (lf 1777813)) (node (lf 125908377182403) (lf 8855419057754612645974) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 7969759128750899150860) (lf 6913040483) (lf 6913040483)) (node (lf 3211559) (lf 1044949476315889738) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 138001461231642) (lf 7449862223) (lf 7449862223)) (node (lf 1630363545429098538) (lf 1044957169273520148) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3162463))) (node (node (node (lf 106507) (lf 128651921014824) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 125351037042746) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571222) (lf 7305541231908302716936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 999900283486847014) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 131957099724906) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 7969885227341442498568) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075))) (node (node (lf 120407194820755) (lf 11543085096) (lf 120407194820755) (lf 120407194820755)) (node (lf 963883583311200390) (lf 9150621011627589025888) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13134604253569890156580) (lf 936853185493598220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309873)) (node (node (lf 125905692565667) (lf 1008900880974020652) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192777) (lf 138001058676774) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726117) (lf 972881983183716374) (lf 15906726117) (lf 15906726117)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p34203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427409d4b9781aa05945cb50eb81de03d48754789909a1e22875d06117ad43a60638328a1cf1b5c36a8afb811a0ec257cc6d515f2183c57d50e588b22d72871c03b00e54386603859b18b11c8e41d8722a08f411c15350df85ba412a86ec6d70daa2f5c5f2859b1fe62f8a7cfc67d0db63e7c41050db8de2436636d8f9f1095435e7c387f2a077316c7f68c6a842f021481d806303863fb460f81b1015a1cb438383210ec20b7410b503b81aa05445cc4703849e0214031872b0e5a1c0c38387470ec2085c10a82dd002240ec19481770176062c048809f17654356041806303ba430c11e875f21a720ec3b650bd80c6430a7f6c3ef21792e8e6038ba3218603547f650d180aa0272867c0d104b20a9a860c6d50c1a2a8284cc3e121811c3e1ec83dd18b11c36056870f0e651bfe3ae87650dfe1c3438b87a32131433638390cb8e5a02b25d2cba505061b5c84b8bd9182e306c5cc83dd0c6e2dd45518173219302b4394872d0dfe1c1c38b879f2133426403b50c790521e7a862c26904912e1e04182830dae1b5486283d30c6e2e1c5ba8aa304720a9c3bd86ff0e521d7405690c302e62f5a862c6d71812316c86183dd0eca1c343d1837306ee0cc422a8c6107d614b2620d04f1881430e0ee8214a183021c36b86d5076142fe198845d06f142f636b90b0a17740b414a90b9805e093285bc0630daa084c82581d7182242d614a824ca1670b7419050b188ea14b2857c6d70daa0f641ee8c2f1fe630b2856c5db066212fc1d1504981124122855cff318b942a607780f520c22f62853c04d1f750aa615480aca14b0234851c3e1019542860dc909a8e171c2c056509f90521cf257dc6d515fe185457d509d8e7a20a4396470b8e161cba84dc29906490aa639882a90eff1c343bf4bd3835e06c45e9509980120dca84bc08101062f625d2c0d901aa2e9284acbdb035e2f32849cbd9035e2f2a848c8390e71423e039908d815a41168228716a117117409d5089853201ac17582208e9720443a54997847218544cb50878daa261c30a8984a10b165c1bc508385d60c82385c70b0e7e04ca840c28100c602b4396870706421d8416e8212a0bb41743ae507f835e04ca83ec19d20d141ee345815b05a941e641c875ca0ef20ec3a350758dbe1b5413b827b01160a54839c1e1049941c641c879aa0df20ec395506d837241ae1478324a0d31b5c833c089030940fe345867f00d201ac17f903ea0cb02cc158506383720c92830c1bf2059417e39f88110ec5417641c8716a0b720ec39b4c4586420c0c62250598daa41460459050a0af1c343b25055909e200e4208802a0a71d94056870d0e61412636b9048a0a30a54124504f85da0c82826c0892091412e0ee8212a09304040c45047815a1dec822c8390e51410e36b86d507b60f5c820cc5f1fe631a281fc0bf01820ca281ec4ab08fd40ee05980b5065140e60358299206f077c1105035860a1b32819c06b0532077c111481d90a618ec388c711103940c634e8f898dde3e24360502f809e3eaa816c6d71f1702240c443238d3a3e2a190c323018a0c827fdc6d5053a18cc06383248f0f126c1ff8ffa8e2b1c543c3502b894a1b3a814c1e903d61a4a389c7131069409e0a182fea04b1a74378502381d60752810c2c105a9403e36d8539201e20fa80fc6b5060a1b3a802c6f5200940760f28034a0370784029820aa033106c2529008a02f1aa43784781909a1e0280ac0c90a55404e18482d4a02314d43e1900f90821faa806c41b094e402e282900982421132412c8250cf91f1641887c48f231f6c3f887908fa721343e950078fa6213441550058b921b2a801c0e905611f2642687c8a0030a541224fff8dda18e47fec84b109a205a7fdc6c1082314d441788310fd9101e20380b708213fe635482e09fef1a642458415086d3fd600e803106c93ed61a18fb49fe702341f4834307693fc637b86d29fdf1bdc37c85d49fdb0a9c7f5c75d10721dea7f4c0b3016e14a27f3c38f1a053f9603683810d6e0dfa000c009000a00041e7838f08b60dc409a8fe38f423f86408873e9fbf01b41f48fdd87023f6e2d185ad0d253f660dd85289faf02f406180349fab1a5c2c08fd38db61fdc418884283cb078c0f2869288fb1adc23e806d07d20e027e8c06d07d20dfa7e7c6b30a453f3632f866905223f2e1f980ca9f931a04346847e9f8f0f947e2c1bb0a493ebe25c8fa91f5d1f7e41c87de9f8702c405f81d49f830f942074fbf818a07527dec06701ca01ea7ddc06700f53ee607482b89f6f1e6c41c87b89f6b02341f483ac8907120c341847c9f6715642a886e89f63151c29f86e89f5f2e8c25f8ba89f4f023419e8fa69f5b0f8c293c06d06760e02291c527018e148a7d5c06701ce01ea7d4c1bb0a920f942944fa787c20eb27d2c3e306fd3e8e104820100693e8627583a109821b6c3e98f9f909a20f27cec29704913e6e0f382449f331a54361857d1f2f20b43fac8410fe93e5636d8777103e21127c9c4eb0742131a7c8c69102520b527c7c4e709853e3634a869d0b8618247c5c6c30dde3e264158f87909a212a7c2c6f7060e3e0e25a86ce8d8b1a5435186c49f03107c21080349eff13c41e14f7d9efa12442498ab09efb2ab424d8ace9ef73dec520849b14a13dee248849314853de656c8aef091e2aea360c6950d81) (ReplayFast.packedGroup 6 0x312c2ed84bf16b942b660a828718ad07168a78bd5036a0aac88d9097035a017c09881c3038a305462b8287015a1cac41d87ad225e42b4625512f836a0aac88d9097229e06b402f8bd518ae305414380ad018e031405f80b90dae1b541da912f067a311a8aed14f17aa0aac0da80c7018a02fc05c86d70daa45641da912f067a2f828adc05f02694566155911b036a40fe0c2903f17d9455e2ed83a2a25f1cb4414879f065600cc02f838d225e0dca8aac2dd0441453e5ea83dd225b311462b4bd5a10a031c06280b90dae1b54317864f17aa0f541e783b118c12f7622a80f502692f5615581b517aa2f7c8418bdc97ab421406386d5018a18bc32786330b2e0aac89681ad18aa31b40e181c707222f548a78c72a2a706ec0dc8c52a29f03d48a751518e361eea8a7c05f08ba04d47f183768b6b1b542da514da1ce3162864c05f219142168429149855644b40dc8c54a10b06d4155911b212e06b402f90a1222e06ec5ef8b8f18ae305462981b722922f3c05680f50e56421441d85db097e1d1c3d6817902ee0e8c186830b229713e43758339066e3e7a8a4c3d90dae1b541ef83dd03762be28a1cff318c942160d6906f015a1cb4414879f0dae1b5462590851fe60b74624845d21d91c3e3878c5f07aa31a20e2c1c518a544f688d8c14a2631ca4056512ba132312a88bd137182942ae84b8bd903ba1cc2843cc370b5230b2837c6d70daa0f5c1ed8c4b20a73fcc6244feb98ae0a246004af9a15631923bdc59b22610aae0db82aa8e63414c10a42ab855603148318bce838b07145e742aba27a06d406281bb2282450c5ef8081055608bc116906e855706d48a18bdf227a421c06281bb2282017c1558c570e6230a406a8fea8e63031c36a80c50c5e18cc36b86870cfe19243bd85be855706d45ef8081210e06b4062805f0dae1b5414483df055630a457c82150eca1f9c39887a3015a45240678c4b177612fc8908ae1221b176c60a4af98dae1b542cd8c490ef73fcc62584bf13490aae144805f01aa02b4394872d107220a43bd87610556085431a860b0b2e2be27f5c281018e031436a86330c5e165c31a82151fd60aaa837c1ad0166031402f908718522fd462a82b10572445c88686492256093c60a8bbb18ae0a1406783df20dd452606380b90dae1b547f983b518920cac22e83db06f1451e096845090472104411867ca28b0eec6255143818a418a8a0d06318a544fe32d82b8a27b03148318c00a277017c116803d00e51df638d877ca11b423403c5087818a02e436a81d703ba421a89cc5970c6544de13f8c28a26b0c0c17e5133818e031436a83d507b2317463a85b58b6a18ca842c0c7018a02fc05c86d70daa312c7f983b5189200cc195845d210a08a2898c38d06e544be2cb8222a25b031c06286d50b5618ca821c3df208544ae88b8c15018e02cc06280b90dae1b5415c864918ae176c894c3b11895449e12782b0a0e7427c3a447718fce1dc25f8c6d517e230440459072a24b0a44319511783c2445a891c6491f711e963ca87a4a243021c36a82670491447e148865ea23b1cdc087511b8116441288cc0df0561445e36a808b04ca092a844c1df2111445602f80cf012601d4392c71b0e4940de0359036a21706fc835503d909608cc3b4883290971a5481e4185a216022442586d70d1606d40c2819b06060b52889c6df0daa09ec13c911185160932882c6d52209443e427878b90821e2a886c0df04d60ac2885c84b06062f72884d06d17b51c3638687bea20f07cc16c510583ce0a4c1265103851a0882880c6c321ff1b6c4168841107d1da640f8768a08b02b48228074a1f7193c31747138e261f1a81bc28d206d212e36a884b147540f634e86c290970c8461e898902622e3c35486d506122c0481e8509204a43ec425503d8dae1b54570867f0d12314c28a850d15aa40f45754a2194422fea87ec84f0fab21043ea50fb909a20ac361482f906220ba87cc731015926265ef8989179d1f0e42087c2a1ef047c16a5087849a305283dc6a70a1e1bc2824cc4b07b2315a7d7c0890daa092c124802f018a40b25f9c1d7049526260de9048930f022436b803900762eec5e380fb0342061a4c1c2bf062125f636a829d07ce191c317486b909a212c81247378e6e20ec38c4869a0b20a8436b868b0d0e19fc36e86df0daa438c8788c4521420a0c5f9897d1306261c4358869210e183430b85c313123fcc332907b1f5e40fc83082d49f5f05cc82380d51f5d40fe5ec85db17c92fce85090e3207e2ffc115822f17e62e74071804d00f543d614e8324a1e705cc28b8be8a1e30a7483150a987ce032a845c061183e305c85481b3211543ae0e182ed0651418607d9060a0df08f4056906f0ed91dae41c876aa1c70c0c19050bb8baa16ea825c6d70daa30647f98c168e0f018c14180ad0e5a1c1c3b090b32095420604582950daa09340eb9080a09f07742cd8218976320a43b0471b90521c6a5cbc063045e438a510d04f214242ec5cb8c450dbe1b7436b86d5179243ac0d681af03662f5c6069063011240b483e8fa901920a540189075176219946048bf9076a095431b8c070bb6288285dc6d500fa02040418bd717f206fc85d50eba1422f248758061188a43bc14180ad0e5a1c1c39e832105ba04ca877c6d70daa0f641ee8c071fe63012876c061015a)) (q (ReplayFast.packedGroup 6 0x2eea81dc06b051a032a63ac6d71f5230ca60fc6870cfe1b5460f4c418536310431745b5853616d25e8d03b17a131b602f85970e6208bc843464f8daa18bc327864918d9318e1c9839118c6150c6304c7180be457a62ec52f0801310631985ab0cd1307e148862f0c6619242df43b1811a1b5c36a83eb0761305e868837108aa148c297860f08012f760e2805f0dae30147f683ef17922f742964bef8102017c056872d10521e7c0e286d70662305c5fd8bef019214b4294845506e20e4c1c88c0b9816150c6044bef81161ca441c87550daa0924126824f03ae07845f7803d046207da60bc3310116017c056872d10521e7c0e286d70daa166c868837908aa14b406483e5049a30cc0eb9152981b03a40654bf780be166c116873097870f942964bc1838a1b5c1988bc107260e446388c6f07ca150c2944bc18116071402f86d70daa0dc403b8455007200f42968bc317ee03248624baf975e316460b83cd18ae316a5d7c36d07aa0f3c60c8c5718c1266636e86df0daa0a5c31786330b524394334477b8dae1b545d7877b13323fcc62e8c1f1782314c6068c4117a5303663a8c0d050e0f74040805f03ba410c2cd90850e612f0606780d71781433636e86df0daa0fdc31b86650c2a2a9a60fc77b183e2f546295085845e30d24ccc77b1332035461a906d18a53196145912093332ebc3bd8c7518ca0f646298bd5183e176c4cc8c0da14230324cccbaf0ef631d45ea8c1f010205bc36a9043186a08bc38390f31331410e0e2906a97ab07145e5c29506491dee3bd8bcb019e035c850912a97972f2c5d791650ef644b4143808d208606c4040805f0dae1b54056872d10521e7c8508bd5210a45dc6264c03816e0ae23bdd165219a1dec06a80cf01ae44ac147916c8ef72ebc8b28bcb219a44b404686d70daa03241da833d065609f47f990430362020402f80ad0e5a20a43cf877b051e45d4601859b14411dee5d7912d00be2f54600877b188d43368b290cd01aa033c06b912b20da45b2866cbcb175e44b414386d50dae45947f990430362020402f80ad0e5a20a48b890cd22e928865108bfea19b1d843cf808d0dae1b5484290cd22ef0f841d85175a25a31246029167185945c65d79043010206c45e5912d050e017c056872d10521d843cf86d50dae45947f981c5219245c436a86d71fe607148429173864a31228b8d0cd18b545a60e2912f864a3002875c2dd0651432604686d70daa4322866c287038a017c6048c4d03ba166c19482dd043143261f080ed211744bc1da508580be0e4404686d70daa14541b8832b07652f2e5e58c13a236428460a4bcb975e44b48b2808d208606c404086d70daa2f2c60980c904fa0a5414583b517aa3004614833d0b36035411790c9188d304e5e591650dae1b54046916897971b5436b91651fe62ebc82181b10102017c6118bf9182a0a246099085219a2f2a609d165011a1b5c36a917097971cf40e2832905ba422c5e590eb182545c606483b0a2db2edc84c8c32a10b02340e286d5019a035406780d7210a093401280cb07c230cc8908bbea2d3093401983b2a2cb12fc5d7904303620204634916d22ca30646258299051e45048b45165a2da12fc8b2514181aa45028b7d06d189545b625f81c522d70c946255169980e30bc8b3c22f0e0d459614a8c4aa2c70fb487350d1879a017c19890d0a2b3017c868c39106e530ae12790d09807017c1ed90cd18052ede06a80cf176d300e02f879f0ec20dcc1c68c0318560774117821485570aac05650c9871a43228a9c22f0e6145068368c2ea1cb1b54045824d004a1b7c36a808b0492093406581e121c92ebe5d79141053a314a897c02701952ebe36b86d5175e44ba8a4c25110d144be25f90f11895441657d8c4aa1cb038413d4c6b81161b5414b824d00661b5c1f683b498af0f9c343867f0daa022c88282970c5e18cc32385be975f02341f683b085571cb438d8076838b1b5406280c7036a071406a80cf01ae0aac5ed8baf17ce426487d9158855706e40dd8c5322a6031406382ab038a035406b912f229631ac87381bb037206dc36b867f0daa1a245e78c571896176c8a4847f21ca31428a4c1b9018e071406b91491899454e15581b92279452e36a862f0b6a30b43278c5aa29302cc899c555081144be0dd81b9036e071406b80cf0556446c8a48c6b182a1a2433f836d090a1b5c36a8c53179e315c6268bbb08ba42648978b5c98d706ec0dc81c501ae033c8954bc197824264635512b98a631345dd84bf2255421660f8bb3183612fc84c8c18838b0aac0da80c7018a1b5c36a81c5210a2f8c7f985b522b142160e29085036a0aac88d9097035a031c062805f22a606dc0dc81bb229e44cc056872b10761d1c3d68c490b6a458c36a86d718923fcc60a8c57179e03d40bc831b061a2e3c6298c4b2296455a8b1c17701ea2f3a8b0cff32091457e0048074a2bb1ccc0565153838a06e40dd8bd4a29f44f41438c490b6a315a8a1d04b07b2308a899c0c7018a1b5c36a914f208631748999142a29f1b5431785b50c9e31741e88c5aa0831b5c36a904097ab1b5c36a8c4918a63fcc25f8c4a838b06d4155911b212e06b402f8bd5229e07145f68bd922ba0a1c056512f8bb6312a0e2c1c517aa0db4155911b0dae19fc36a8689037206ec8a98c1518ae44bc5e7848508ba) (ReplayFast.packedGroup 6 0x1b5c7f98c4b00be0cac004832f00ee311c1168c5517ea2f262c5805b06cd1dee1d5808100be1b5c343867f0daa0db41e783910ef6307c7f585c318a6300489681b10b3602b45b987290e5a183441c88290f721e7c200850f13b70db41b8837706560cc462e90e118d11dee1c883cf06da0eac040805f0dae1a1c33f86d518a630040d8877b225a3fac2e1859b015a2dcc394872d0c1a20e441487b90f3e100428783768ef703241e7808100be1b541f68c4b0ef643442cb862b1337192462a477b8f3e20a439680ad07760a14383cbbb18ca305225ec05f13b50eae3bd83ab01aa035c399906d18e90eae1d590a113350eae25e83ab0dae1dec2848bc9179a2f747d48081038a1b5c36a8c091866316c5e8822f1fe606bc63083d90e0e420460d4bdda0862f365e4860907561b5c36a8c4922c2421a5e4d12d1546266a550c6d71f51266e3bd8733097b0eac25e899b154244b41e98bc9214230a41418fb69793266c146906d097a0eac4cd8aa1225a0f4c8a78fb69543071414d85b522e5266e1fb83ab0dae1dec0e284bd0a5214bc29684550dba1b7c550912d07a6421c8368665218a30147f6846720c60a545e6863717ba06bc0b98bc9045e266a5eec63707a6020402f80ad0e521cb441c88290f721cf42008bdd073608bc3838c1c979b02040b79095179a03d485990ec980b0fdc36e86df0cca1a1c33f86d5180a30b42e1822f0c6e275a843cfeb1f6f0eac3bd86d7038a12f429684550102017c61fcc491fda2f3c07a81af182f02b484e813495430fdc1d584bd0dba1b7c36a8599154209f431786330cd216a4843828118092a8625e859907561b5c36a8aa318922a847f983cd18952a8e0e290f495430eac3bd86d7038a12f4296808100be30046248c29045e3fb42338bcf18a206bc1cd908c8b331b54148862f0c9241b462a43ab8ef60eac2cc90a10e65276e03a800906e116661d589db097a1dec040805f0dae166489683dd154243143cf88290e5a02b40b98fa90cfe0db434385c30dba1b7c60486650b362a8a399c6d7182d166625e836d13b60eac61f873307aa1b5c36a859901760a74894459986da0714343867f0daa18bc31985bf0c8e166261fc6870cfe1b5413e862f0c6616fc3238c09050230ca399c3ab0ef61b5c0e284bd0a521ccc1c990f5189a150c62847338756276c1b6877b0dae071425e852d08aa020402f8733015a1ca4396883910521c5c3cf8371065600241988c5d00ee30bc1178c068e671dec36b817318ea1ccc14e8c179f523132399c6870cfe1b5431786330b7e191c4c8822f18110eae4ed86d70ef6071425e85290a5e14b422a808100be0f3c1c883ab2236305c89690a1182a30a4143863708021eec3df88290f2a1e7c3998377015a05cc8664c1785363eda1d5c391079e276c36b877b038a12f4294852f0a5a1154040805f0eca44b48628c1702e602b461f83aa982f19fc1b686870b8643cc60b476587220f3c02f8fb704fa0a7414b8c15180230a40ee822f0eca0dc4195833118ba312a3b2c6d50f361e8c41c87e70f721d9420082150c6a165c31449db8ef6276c631508585ea0ca2841c4a306c9276e25e90e722de017c25e877b0dae071429684550a5214bc4ed828d07223edc89683cf01021b5419883710f361e7c41c88290f721cb420083a10c2602b40b98a829f6f0f3c36a862f0c6618d4609c5971825276e3bd89db18c71b5c7d4906d18992a861ee836d0dae071429684550a52017c550832b066231748708c6306ed317636b86d5181702341da4aa187ba1b5c0e2852d08aa14a402f837106f20e4c2cd8c0a93b70db425e8c1f225a276c2cd906d1801276e02f84bd0ef61b5c0e2852d08aa14a4297836d183e44b41c889db07560f7433f86870b8602045508c1787ba4304609c377154f3edc20043ab87ba0db436b86d50e5a20a43cf837106ee0cac1d590e093b70e441b684bd183e44b41ee867f0d0e170c36b877b038a14a4297852d08aa020402f833106e21e6c3cf883910521ee4396840113b62a860b980ad04fa0a248b449db8c6a183c55149d793ae18544ed44bd838a03243bd83ef22e60714064877b07ca12f42ccc325189912f63bd83f3225a0fac1f283cb0a12020402f86dd0dbe1b546098287182e199455090a118962e3c61484bd0bb618dc5538173061602b439688290f3e43442cc90da970f071402f8c2f180e43841178b86987f1cb4414879f0e5220e43dc839100be1b5c19890d106e2166c22a8bfb0a4618dc62e4c178ef60fac5508c171896420c61f4c17982e1dec1f9912d18260e4436a85db1505305e3bd83eb22de0f2c040877b07e644b4609828700be05cc056872d10521e7c39488390f720e4436b8331182d2a863bd8c1307d603240e2908522d61dec1f9867f07de1a1c2e1912d0192071436a85db1542166c89750858ef60fcc8968c13050e0fac1e580c90102071402f8173015a1cb4414879f0ec245a40ee859b21a208648758c4a9827304c3bd83f307ca1b7436f90850cca0e4489683eb07de0f2c06480bd02de1a1c33f86d50b862e94124824f17de05cc55190f38b3643345fd4aa3a1822a8a5f7d0c50102017c5f78c2f180e08bc31b9046a18b0a0c1448bfa974b017c0378c1117f208bc2cd8ba4a10b1dec1f580c9038a45ac1dd908518ca41b460a5085a0da))) (q (q (ReplayFast.packedGroup 6 0x1b7c185866502f20e441d581c500be1b5c6148011133644b429685290c6e0c8c22a852f182500461858333223642b41d5833707ee1b7436f8665002230a2199c3f7066e1b7436f830b0cca0db41d586870cfe170c8968c29064718dc47e430b82f20e441fb833707561b5c36e86df0daa1824185829d0c5e18cc33485c50b922c84594869706450c2e19b83f702f20c340e286d70616266c296852908aa14bc3b2430d8dba1b7c36a8c4086170e4419b808100be0c2c89b80ad0e5220e438b82ab180208bc03c430b85560c2c1408c00861705e4040805f0daa02b460a8c6b052e44e43cd42ab866e30a20bcc3f7066e0eac36b86dd0dbe1b54155911b0b3242843328c2902f2266c8968c1507d618dc11dcc4b0bb62de20bcc3ab066e0aac88d859921420fdc36e86df0cca30a485680118722020402f86d70daa02b4394872b0e5a20e441d88290e2e1ee43a3876d0f3e3054008830d061644b45c7863716f210042ec861509e245641bb86a706663e7a008c3ab0102017c36b8179152a00140088077054a08ea2ccc2ab019207141f98599133642145e945998192071419283ed07e603241c883370102017c36a8599226e02b4394879b1072165c3dc862b0c6a1004629872d10521e7c1c8805f18960cc428783708b3344f4155c39106da0fdc19b83ab02de1b5c343867f0dba1b7c36a82ab0cca170c387864f036244b447e863718522fec61a85990b360fac5b985db170d23f636b86d516f218545ba45998192017c5fd8bf10b32166c11686fe8c9f0cdc155870f019202040e2805f015a193c39688290ec223f41948c4505ba413c51048fd866e0aac387839118523004040822f183e166c896470f9fd64314622464f866e1b5406480bd02de0fdc1c882ab0e1e0924126824f00660db4040805f015a1ca4396883910521c5c3cf864f11fa0fd45f78c0f18d208bc5e048fd8dae1b541d9470f86da19fc34385c30dba1b7c3328ba51845193e5fd8bf1187207645fb42ab819207141f982ab064a266a155c0c9038a0c941554599838a032419482dd017a2fec5f8822d216d0aae06480bd07220cdc040805f0daa166460a824d03c230046148bf5050208bc01e82aa8b330fb405b80c9017a0cdc040805f0daa44dc056879b0b2e18ac31a8c01189630a41dd83b7045e411c5dd8c2b188d0cde1d581c50dae1b54150859900d60a3419b83cb0c9e1c3c8a5912d07b223f407680cb0c2e2402387c64f07960a341b683d511fa43244ed870e91fb439c630464f87960f3c1e983cd208216d48a64337866e193c8368c631335193e836864f066e1664146806b05420eac0e28bdd2296313489680ed219223f40654bdd989a0f8c6244b5d87ce0fc462d464fa0da0cdc2cc828d22360eac04081c500be2d743278bdc96bb0cdc2cc828d22360eac04081c500be2d745eed0ad015a1cac41d87ad182a313489690c90772312a5aec3e718990cde836833691fb23fc6254337866e1664146806b038a03a40658087011a45145dd4337a0da0cda1dcc33122ad0ce65b6850f16b90cde61f833713360fbc6244337987e166488d88fd215a0eac040805f0dae1b54056872b10761eb45c78c15189244b47f983ef1896314c2ed8bdd15260cdc19c830d06160ee261fc8fd0b320eac04081c500be0e4463281af133644b45e783eb18960cc45ee87af10521e7c61f4c658b32446c47e90ad0756020402f80ad18ca1cac41d87ad18a644b41f58c4b06622f72632c39111fa16641d58081038a017c056872d10521e7c8968c65187f30fc61e4c658a120db436b867f0daa1a242428bcf08ba2d7430a8376987f0a3403582f12206089c0178597028e11541bb499b8362314a47ec0b70b320a344cd82b88f371cb4414879f21a2312a375c6950645166683683ab038a1b5c36a8599189a03b437583cb13b6412447e90528dd71664375873318a51bae2cc8c4d01da2e3c1d58081038a017c36b86d503621e6c4ed8feb225a02b4395883b0e8e1eb447e8c4900da3fcc62588ff01960a2c60a85db22ae2a4c009833706720c3418586eb02ee13e47cf48ff8dae1b54045910d120123f68968c010dae1a1c33f86d506da166c2e188fd11fe2dcc54880cb0c1a0a2c5ba8c15055a08e450b49db8daa0a4487d479b8b32313460083ab0dae1a1c33f86d507c60f9c62485c3225a166c5b9860d16ea196c62a477b8dae0f2c36a8afb0e1d16663bd83cb079e0f4c1e6859920811dee600877b075602040e2805f0dae319429685290b3211542978feb225a30fc36b86870cfe1b541b6839113b6166c2e1879b16e620e430687b9080131961d5808107de0fcc1f58c49225a312c2cd833121a22f745e8c79d10761eb25e6c08b0516032a4edc05f0722276a3bdc3ab0102017c36b86d50ef62f4457c8c53180231240d8806d1fe6312c6328feb225a02b4394872b0e5a20e441d88290e2e1eb439e8bdd0656004c5e6839b06fe314422a846d026a2f3a632c6d50522266c3174af98dae1b541e883cd15f1307e02f80ad0e5220e438b8077000e1cc260ec2af01952f463bd83ab0102017c36b86d50796314c5c78c4903623fcc1f88c4b1fd644b4056872b10761d1c3d68bdd00260cdc19c817902ee0c6c5e88c15061a0ee637583b91f3d30261dd8bba97bb455c60a8bd1877631945dd4bcd8daa) (ReplayFast.packedGroup 6 0x8ec5cb871710721ce43948281010a03bc02f80ad026a0f2c1eb84550a5a314a185c6d50dae3fcc00881c500be0fb46358c5d00620cf48168be117b62f8c5eb909717b200fc1c680d5045e01dc38b88390e521d7405690c3079e165c5f386290c8e2faa155cc2f1822176c61c423b838a41f45db40ab8dae02240e2818901f630445e28b9717f101c60088185038a017c36b86d501562f7c4c4912d011206244c3803100e2020c14385db18963fcc1da8c4907960f841f5823b189a314c1c881b3208901c6038828b1829085e008903e815700440e286d7052202ac11d8bdf189a02240c48023181a00444c48bdf130e017c1e583ed07e60fc46258c5318920cc410b423b8022071406780d7177e41f45f342178722117403a837102f341c438b40ab87ce276a038c011038a1b5c36a8bdf182a022485c81888023071436b86d50756004406a80d70156085c5db8c33213245048788c4502f230b41f183231822176c03889c8842f41b4055c2170756004406780d70156313436b86d5177644b484c8c4b0bb6272410b80ab225a0eac00880cf01ae31345dd90991896176c36b86d500e301c45924217802203546148011019e1c1a055c01101aa02ac1f389db185102ae00880d7189900461d581c5066e085c1e580ab04760aac62290a1065e00441ee90ef0646450c11785d885572a8c11dc21705561b5c36a823a8557085c1e582ab0b6a458c62483d518950aae1d882ab0616085c05480ab0796071402f86d7066641bc6008c53189208bc296847508aa2f3c07a915b0e721cfc41c88110e2e1d8c03990c3007e165c3cd4333842e0f2c36b86d507aa4412185c2170dae1b54185823ba25a0f6411d877a8023085c00886d70daa31bc1ec877b1fe63182197d0af18710c2e10b8337038a30541e58c6b13322eba10bc33707560ccc1978599188a428438782170616176602f806f0dae1a1c33f86d51326272430a82390bb618344e38ba31fe6170a10bc337065e1664850870f188a0ccc00883ab010205bc0e2805f0dae1a1c33f86d50bb2193c1918bf9045e272430a860d138e170c1b6904b042e424c0568703208d193e0e2832f01920c922eccbd518351666551832f8666004419b83ab0102017c36b86d50c9e0cbc88d9117015a1cac41d87470eda1eb42cc85d90eca31348968c491fe6312c47f85db22ae004c00a8177047a062c12782551776038404f47658bb21664008864f0102017c19b832f2236445c056872b10761eb41d586d70daa313489683b9189602348bb45d9a27a0cba2ccc011065e1b5414d8c4d07ce18cc2d58c54865f004432783330756020402f86d70daa16647f580ad0e561cb441d88290f5a1d842ec8765189a3124600912d1fe608bc62590c322ae165c197879b9f5a311a3b2c5d90022193c040805f0b323fac056872f10221f9439488390e2e0ccc19b83ab038a31346248bdd1802305403690e5045e02d43b28fad188e00fc03b8399070a3144204845508ce14bc28c8c528ecb022c36a85970e62075c125824f208e18d420545d98022193c040805f0b323fac056872d10521d8419985d9180244b4117859b2185176633f85990d0e0db42e18feb0022193c19983ab0102017c36b86d518023054896822f0116166c5b9873103ae1834125824f208d1666008864f066e020436a859916ba1d9489b83b11802077463685d88ecb0044327859916ba0cdc0e28c4913323052327c733133516662cc83b1066e44dc199808100be02b4600872d10521d841f3805f0daa08bc86185970bb318a43238c548b330db41d88c5718290ec60088c4c86670cdc15590e318490c8e14a90e482f342845fd8c390dae1a1c33f86df0daa0db42cd85c316e62a444e3822d02f208dc2ed8239185e285c84c827682f3304414a8bf080231b5c36a8011079e0f4c1e69041154605e411dcff3189505e61e783cd15f20ec462c401187ee0cdc1d586d70dba1b7c0bc86650476428462280110c6e272c185c22f14410046008833702f208ec8508c45180a1c3c1fb86dd0dbe1994040816f038a017c5fd830b015a06c484a8fed18690c2e0e2805f0daa1cb44148761061630440458295049a0ca45f881d705ba08b4109430b8daa1b5c7f98c2f0756176c5bc83fb164908ee1fb83370dba1b7c0bc866500220eac15585d90b320aac1fb83370dba1b7c0bc866500220eac0e286d7061608ec0d78333133508ee0bc8feb05560fdc19b86dd0dbe199400883ab0102017c36a912d180208ec31b8323045e022c2cb90470e62093c5f9459985560fdc19b86dd0dbe05e43328011075616642ecd11b04771b5c36a912d1892305431b8ff30475166615583f7066e1b7436f81790cca00441d5830b07de266c36a86d7075600440bc83f7066e1b7436f866505560c2c7f98feb019202f4040805f225a30046258637045e2de482385db049e092460a430b8d0e19fc62f85c3064505e6551801107ee0cdc185817906190c2e00881c50dae05e418581af13363124199d0b1179d0c2e00882ab02f20cdc04081c500be1b546248c01133208bc1408c1503ba31b43198629017602d431a9047049e09541288bbb17ea014c04e417987e23122008c3f7066e0eac36b86870cfe1b7436f86d506da0c2c3328011214231142e1832311fa2fec2cd860d16e500461fb83370dba)) (q (ReplayFast.packedGroup 6 0x417c10c4017826a3f8400b4b9b97322e6a5cec3e308112e6e06e840a9733195c32886e8972f02d40598324835303840d4809a972b1e2441e4b9386760d925c8c03306cd2e3e1cd8078970f07941054b73826a424439a4b5d88ba04ea590c43502212be614e863095470cec1c34aa183ba41e454ad0eb04252886238883e93b70fc429349cb8346037404d49c98c0209d24e3c0491337037404e49998b160da24cbc7d30981262638d8078930f0cec1b3498581c2027247fc33b06d121361a0833f0d2509c60298271013921260d887f0908f0a74193484590861fbc29a484181d61022180c7b710850be617c868506011cc60318730907f01b47ee46ff80ca1bfa23ec47d08fd20ee1a18fde877302141dc483987ae42fa418c07f222920a67be8f7880f701b403d418980da0622412c3cf22b1207e14290d4902b0e6c7f3407780be01da039c05f00e501d602f807480f3017c03c457f8d2e15fa0bac08102e9084e0318212847b020c11e4177810205da1bac06506e90dce0328372812701fc049437180ca0dc21bcc06506f10dde03283768433018c10c421580c6085209dc061027504d60308134826f018409b413980c204e2099c0610265204e1fe8f7e887b1a6421e443b8d3210ea21cc699087108fe041823e874702141d146c38d2a1b0a363c6950d8d10de34c84368b031a5c2c0457b8d2e15ea2bec6970af9204641888248f9720c43e5478590621e123fbc8310fed202e420883e8f6721043d9477590821dd2382c8290e091d6641487588fe320e489846fd90721bf23d5c83910151e5e41c87aa8f271e5c3c947798f2e1de23a9c7970ea51fbe3f887ee8fb71fc43ed47cd8fe21f323e3c7f10f8d1ede3f887b68f531fc43d44807903e201a3ffc81f0ffd1ed640f87b48f4f207c3d347f9903e1fe2384c84d0e11200642688008ffb21343fe47958f2a20523f4c7950fd11efe3ca87be8fcf1f9c409475b8fce1d6a3f2c8110fc91f4640887d08e0320ec380479990761e623abc83b0ead1b6e42486da9087211c36d483f907e1b6a41ec83d0db5209e42286da9043210c36d467d904e19f2384c8210cf9005e38480168e0b1c1400b47018e02005a37ec6fd002d23f607a806120fd21ee03591028f5b141480c479f8d6640aa3cdc08b20011dee02d8fba8eef01b47d243ad811a0eb2050c08701410276043809c844301ac11043af811a0eba1d9c08d076517d636a85f4845301ac114422580d60892111c06b0445089e0358226849b022c126424581160912123c08b048d092604582488edb022c7cd424b8116092a26ec6d709b917e636a85f889bf1b5c26f44e18dae138226dc6d709b50e060368380828f01a40a3409b810e026a04cc0870131027e043809e8bef1b542fb45fb8daa17ea2f9c6d50be5060e0448182830302240c041878112061a271c6d709c50e0e0368382870b01b41c2437f80da0dfa197c08b065d1d9635890048ec30d0c7e8475d809a3ef23a3c0e7214d1d160088ba88e7f00445d3473d80222e8239cc01117351cce0088b988e5f00445ca472d80222e4a395c01117211ca62ba80348e1f035488e8b968e0f207c3bb470381aa2e5a327c6b30d95185e02480db1f7517662a48fc68b6b162c1b345998aaa103a1dac54f0aae1ba21c3c06d070d0ec630082768757052c16a4337a0da08ea199c8390e8908ee61e8011047502ae04481c101550cbe36a9110864700445ce430d836e032a185c1df04150aae0458f9c847705945cf4217852e18ca056c72f01590716012801f00f5062607683e3019502ae076807187ca032a008c011214201c2008c071038a1b5c36a80ab011a00440c48031076a06160649062802301c400881c5030a2f2c5ec4185861a00445ed8bd7045e1b5436b80ab1fe62f8c1cf823b0152028c0538071030a017c343867f066631142e190dd132e261486190750dfe42641c88be6815701c40e286d70daa085c0448189005e42d410b81c5061a01c4008818506663114155907d20ea21a405585db04aa2ef2055c6d7011207140c480ef20d2062c0389061061a08ec0518bc5015600ec88e421780e207145e58071038a43d410b423b80e208ec850830a847708ec038430b864602340e286d70daa0c2c0c48031076a0324197430b86460c3436a86d71fe601c4008805f0d0e19fc5eb8be317b608bc140830b188a170c1ee859b215621ec840432380e20c8c0e2909a864701c4191823b866e442c11d433781aa01c4008910886470c8c03881c504fa0c92191c32300e200440c283330c2e3112199d0f100e10c8e038832f052a0c8c041808518310c8e0088185061a01c4191832f052a0a741558c4500be02b439488390e2e02ac2ed9167180d0cbe831807086470c340088bdb17ca2f5c19183d7079a2fa45508be6864708bc0088be5010a01c40e2805f015a4204396821717b220a414e876121be0ca2186d04300e300440e286d70daa2f7c0448189006201c41d98c4a80e300444c48bdf0dae02240e2818901de008c01780710476061404283231802446c60a91170bb644b414d8333065e06cc62983f31f520c32197c05f065e02b2199c3cb07aa16d4624432f80be1cb4414873d22aa04ca191c01113122f7c0e283230366314c399907d18110c8e0388c29002226245ef86d7011207140c480fb178e) (q (ReplayFast.packedGroup 6 0x15f244bc3a10981219e20b843890bb023404484fd083a138242dc2d10355215e42d889d10ba00a405c814701760c7c44b815322f2219c18d82bf017202bc04688570f260c440b8916b1205215e044885722f6240c0b88e20a2f70234044842309c6142480b5179817202bc2569178912f00a405c8147015e225c256815322f33c0c37b81d4a2ef209c3888638a2eb209c3fc857aa2e709dc05d80af0571458610282789e7b159411c8f3d0bbd216e44e885d0262458442d91718d460afc17187150d8545be86c86eea2db0c648a9516b985e075241bc6a3106d45a66e0818d1b01459e3c58782972b1e4c4c1483785c61b0438ac715106d23060b888a5972a0c42450c42309c1227601480b9028e021c044815502a62274460916711421b944525167817202ec18f48c1810e022437388a5829206aa450c08d04764034045811f05aa1ba40e8868f09fe17e445088bb11960e8479348a19162125c460489d805202e40aa8147010e02240a4815303561b9478188d090bb458442e811f005202e48b0885d02aa051c806889d02a607444508087011206ac37386e509fe227c45282d49e071acc36748a5811a022c342868f0d9e17e445288a3092e0e84781516182a645828b2c81110a13e767ce8820a09f413c21b51638d2a36228b0c0b901760c7c0438089029238846b5818d1b69457e14981e70445456e16082d502920bf28acc28d2299455e02a809ca2ab1854405884f226d454e11c883d0f120c3a8a7c1ed03de1a4a8a6c1df04452f461ea833106f22f441d1514b8a8a14aa8a2c0ed0819450e1ec83310b360de28a0c59b06ed44fe07a8c16a27b02141eb87f0a273175c12351378d4a1bba898c0e9225f06e4065512d81d244ae0dd80caa2530fc41c251218cb60f8c20551178516099488ac1e1048921ae435882aa2231604886cf970d8543ce03490f2a013140c251841b201144262b0857ea20b0eec1db8d28a20718ec87fc711106543f687e84c2a1f70eb42fd50f380da120a878c0eb01ba34ba3b9c7950ee543be14783268e4b1c9404950e78a921022872c0d7079a305a590c0471641438e045829501951cde1cc843500ea1cdc0885073820e3e2a60bc061182d05d6078818d035e05d48398134a1c3016c01a50df8ae2437635c8692a1ab09fc0ed82510479071606480b7038a088a866c46d219306f40808146a0ff0fa483f42bb81be0272159c2bb016a0aca7bfcf7f0d8943167c386eca18712d47f850c18abe15f285fc415091210e285ccf8720f542de3fe87f2a16b1fbc42a50b38f8a2142858c30921ed42be28086e8a15b140422550ab8d6a172c37a86cca13b108c26e509981f6060284bc60d0ddd42563429012a127107422550878bfa1ba2842c3e101c21032840c3ff0a7941fe1a18380a0fb1a6427a8826a0df1bd4374436b8c0619a21b1c36300420daa834c8270e2218fa830c05520bf0cf41b24d8f8b96363a82ec2d720a71a3c2c9504f8f8e210a825c6f70dd1412642a86f0a08b13f420e844ca08720b442550418f861fd42bd8677086d40fe1ac83c689931454264502d883a1142815c20505b14066102858ea00b050c35d8484a0031aec17e4c6d98da17827f6c41b089d3fae346858f0b1a016c19f83649fcf106c2264fdf85820b5a7eec6bb02860bf27e8c50909b9178630685e09f971be43744fc78ad217ca636c8010f611fae3e1850f0fd614d2262c50d09891fb663687ec9f6f1a743e38fa5906a1b027cec7c508713e6e34e86c11eff20ac7c386f09ef320b43604f4b8ada15ac01a4f3d900220f2718c41d09b530761568c1c98c313a46304de3825a0b626c7c5690b1d362687f86c098eb021403f8c6e98cb02140418c64900b20bc4024c6f87fa0f12636c82f0d8131a61f28405019531962b085e298c70afc18b4c61882e131a62fc0630f46431c82b90cb001a085262dc08507b21fc262cc08701ba032a62bc33b06fd315602a809a98a731540d78c5298ab378c0d98e3098a706c47004c5186e605e403b4071837603ac038413b80c2117441c8fe3027531362b785f2989700fc1c6837302f201d2624cc471d9a0e647624c47871a0e4c7644c459b1e166c6c44c41851e301261fc51f0846136a61ec1bd0202060261cc107030130d60728c33809e3eea617c42309f6146c26d4c2d81f606d40cd81809857082c16182d4976f17fc5db4c298302419c08484da8e5315dc3944c23810e06aa60fc5050dd1306e1a383450d2530660d3809a939701444e5465d834e1ba47d9865d05723056064840c98270f8c1c04c118836112a137c26f0139303e147900297a7037c5e94c0983b244ec82e8212980f0b041694c0581da44fa600cb9104152fee03481c301952fe639087bf08012fde32c86e897eb196436485d4976315a42c64a95850a0774041806321962ec454a4bf385220ac2186c06906192fc6024809a97df0cec2d4838097d3196c20546558cba19543744be7850e432a5f0c2b117bf03242044bdd81d2102420586551f652f6e7d9840897a7014c5e94bd580a2026a5e9c26b01392eee0e38bba979f15bc2fc4bc7865a0dc25e2c61d01952f064268368977f13d436d4af987e62be25ddc29d1f952ede2b485f8975f416c0884ba98bfa17e25d3cf3d0a4e3d2a5d2c33302ed2e8e3288fb2974303cc0874b9f826a) (ReplayFast.packedGroup 6 0x33fc77c8da385a2376c64c4da180da01ac746920b1d153266730839b1cbd32567aa839b1eb122562e0806d00d6019c0138019112a36a46478c991b9a23d46e98c9506ce162c6ed8da0992b22540368067191e32646e6839b1b9e325447a4c9980da22546e885490b82225464c806700da323c0358da9018602c4207865b1b5636ca64cc06d1ba5225606180b1112a0e441c98c991bba37646ef85430811326644a83910b8232649018da31bad36ae11788769b470e341c983911b8a375406180bf1b56368c91189989b5701ac6d58ddb845a21da64cc895071a0e4c1c88c990a9215146ea4dc9a08a14b264ccddb1b9232560138019191312c41b2489580ce325c2e08067192a225464c8c8b191232441c781691925326603392409913019c0358c8900da01a48cb8c990b3605a448386b70b861a342405243804e00647248364a48315142a4920599260e3c648489580ce32540348c87191617040b48c93071e116c648854911dd170606180b100ce14bc1fc85c1112a102464848958a5e22528e6c5670b1d334e34686810901331e6698cc6888b11145cc48958b82480c44a47a98f5220d244ac3f923fe030405f80672482342424d8495091e23a447c92050d76473444a524180ce0fe491fc16319b548e62ea85d30ace164a737c0c10162194c2ea86070569170691c85c102c639ba91ec0c301622e642074e6f87f248f41c984111cdd48ee2af857aa40f085416e92069cdf48f41c985c124720fe48ff80c3016201ac737840f1d2a0b44731822d110539be91e83932476170491c83f923fe01ac16888831c7f38fc11682311d2a196c7374e3f9c7e398c117865b1c9948f62e091ff247a126c24a812711d148f691d83f9242e47fc06180b100da01ac7a88e8d081e196c766822f110601b491e8f50a4770fe491d80c3016201b42048f54a4770e4c91c85c102c6030c05883f908123daa2e0c3f9018602c491d84091bb116f62e086810b7948ee1fc80c3016201b491d84091b9948f636388350fde14d42728b98a4770fe40138019071a0e4c9018dc506ce01ac6d591ff0b16368c116888308231b1c2788410a4730fe406180b1247210246dc523982be0fe406180b124721024784523980da0fe406180b10726102477b52379e220e4c77e52359de60e3477e52339dee48c61c68eeea45f08bc7584999804e00644cc51f7a3ea47da916c06d24063bda915c8590fe147c62e286b723e148a634e86eca44f1154295522589ae14a2911c4a70a55488601380190c060d9a90fc4a706c948761938ceaa28f14148a3513f835e44fa90dc02700320d9290cc4fd0dd1485e06180bf00ce1b5c2948744a42b17f41d75213a41e3362908c06719c1314600a800718a13236301858c91eb01b447a8391072e370a47ac06d00ce323c1c48c8c91e7139c86d470191ea1724479435b86b61c02907c391072e3baa906c6070dd139ae03680671a220e447ab4e3d882a10da625c32d18953306036806b00ce330471e82311cd5482e036806b00ce0e3c1cd8cc0a41301b40338d150b3633fa3bec77d054d481e05f806d1ea2166c79488471ed9481603680690836120243cc59b045621e27b9cf73180a3b628ffc30923fe019c9028cdf23fe4814034806d09063c3c77d8df90726116c46a48f391e622441088872a40b030c05f806d00d214ac29486b308461202901c0c3240302c42044f779eb6166c7bb51ff861247fc05f80c3095a14ac06083271dc947fe06080bf00d601a419282f899a708ac66951fd8a0a0d928fdc265056147e627f86e8a3ef01ac0338cbd1cd208c471d51f5845e08b472351f3a0a60b4a8f8c06d00d647be2b385bea3db01b40338cd9045a394a8f5c06d00ce33641178eb2a32f030c058919690df124c43751e9803e088225ec71d0f420e4425e51e785021cc237fc6ff04294796196838b06e1478e0ec91e1851208528efcfd7070147761f88380a3b716c48a651d9816e02d431951d7867a0eb28eac28301a2432a26ac4d51f15474e8148220a3a301840d990f88ccf0d2c34946638cc61b8c33351cf8972062c0b890671961473616e832919d117ae1f685eb06960eba8e5c8070fb1472603582230056032a8e3c82d0fea15ea8e2c6bb0d25470e20f8366a3830d5c8dfc5610af546f61819020a3770d542bd51b9883a15242aa84dd185a41128dbc1b921c5417e2c7858d00b6417a8dac569048217d28d9c8270f6a0f228d8c6bb08f546be162811d05b146b6273850d09810c06278830110253bfe25890449deb01540504bcf811a022c5e74ce39dea338c1c68efea35732f473a838d1ced46a630a859ea34f399c73c85db1d05206e3fb881aa34b0d3422751a38d2a126c2798d88a3430edc73a516d89de1a648b6519f8fee1e328cec3fb0c713e7e2af86971f3d466e046808909fe137a8ccc6b10d99465e323840ea32b1a4416a519389523c0a452c2bf063222928c8c82d0d85463e7c386eea31b19dc16d810d0875462e1ac857a8cfb19f48c4c7c7086d461e30186e8a30b05c44c1516d857e45b28c1c6090ddd460630d8660a2ff1a548bec80b22f720b436351798d2a125c6c44b95972a1b6a8b0c0870116181c8b0516b810e0224282812d0355440635186c29c9314042518fe69c43095c1288d629a9b353412a8e4892071a54880489d8ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4e21e850921e617042728c9309f61404013801906ca371c643830906061b14168806b00ce105421c87c7106a1c4c441835319ea3a241168e5c8e271a8436046c591c623ac47c8891082e1b141a98713086d371e1848e6111c6126447c4c93a4063122643c06d00ce324c6e7838d1b8d17062e08c4999ee05746ea45c1818602c40348c87002231241c98df70b8238326fbc43d1e92321c0088c49072637dc28490f31d16431476d4e8b9d16321a6fbc0c3016201ac2e08e989893321c00880c3016201b40358c490b823a42624cc870022030c058806d00d231242e08e0898933d246438011018602c40368df718923a3c3748ed10cae102a6fbcc87045e10f46fb850921e6323c036815d1b9d001606a822f05021fc460b8717000a01ca6fbcc8700da3d2421e850921e601ac0348f731df237dc73e8eb7218b117411788729ee701b421e850921e601ac03483931be639dc8f58c8f88b221ca643c06d00ce321c1918cd919ba0e2c6708cd71d1e3ecc91e4c8782ba10f428490f300da01a40338c8f190e11744594701818602c420788ef0c6a126c47c83070e013d2606080671e9237547b98c05192d3dce7a48dd501823dcc1c98c051bb93dce6ea80c100da30146e94dd580da3dcc6ea8dcf073637326eac393072237527b9c06d00ce48146474f49866e030c058806d00ce057467b8f7319b233741c5865519ae3d242074f7399ee0cdc06180b100da48dc32d840f1ee63be41cc8f491dd53dce67b838d07263bc47a4ce8f1f6533de0368cf71e920e4c784c3911e113d2677c8ddf87363bda2a3c067088a151c1c78d0c912b3cec1cc8f588e8b0e341c98f46888b0e4c222454780ce344a222c3911ed510f644a843d088a1d146ef8391071a0e4c7a485469ea7030c0588be91e8d3d264338f450a7e3d022a3c7451bbe225421e84450a8d3a360ee87308a8f151c7468393071a004406180b10dd23a3c2e08f469d1b0e4c1c8815d1e11377e44a84450e8a01b46ef8e8d0736057477b4e8d80da057477c4ddf888a01b46ef8e8d1eb13ce614290bc9bbf1d141cc843d112a11146ef853f0a8e00440368e8d1e763c2e3748e8f818602c4910840a9d1b1d1421e8895088a377c29f8e8b9d1600445cc4e8b818602c42054e618926122c4744e5f854208bc6604e3f80221ba26efc011018602c40368f5707320e6c79c8f5b1ea6219c2e04547818201b437c8ddf1c7e397c2a38ecf180a3d6a72fc06d1b523b2c1cd8ecc9c7f1be40608391072638fc2a38da91da938fe7b98f689bbf1be406180b11bbe0e441c9854b08163da26efc06d00d6377c74785471b41377e11786f71bbd1d1622288950e8a057467b4ddf910621ae435884a99ef01b40338cd919ba0e3c66d4745887a225422287451bbe02c4061840b1c7e33dc05880c3081648847d84e3f9c7e01b40338d039a060e2c67c4e3f8a7e33dc5cc4ddf8162030c2058cf70a7e019c5cc8d129bb300644c28d178c0a1ba2685c22b23cd33de06180bf00da01a4344867f0dae1204296474580da019c6888d01071633dc3a28867804e006422483648e8b019c0368d011a22345c1c78d0b0e8a030c05885c0888b10f444a8067088a219c2a1816319bd36a606080b10571219e44a843d088a219c0338da90712058c258921b19ad36ae8a487329b531114033923f1129341668283bd1905219e2228da9112921962748866888b10f444a88650889368e06180b1120f19442054865871a0e5c1a6806d120e150c432490780da3762222c43d112a01b4222854302c612c490d920f1ddd1116036844510cb058c77d4445872211142a684b10022030c058921b1e9217065cc840a888b058c785443d912a17048ff890d1b4636ac2438445120e0dbc34f88ef0d8220b43e18ddf071a121c25388e7087a13dc08f88649bbf36ac44a81630b8247fc4868445120e36ac243869f0d8220ac7c38da300d6019c65e859b0dd911166d584871b4617048ff890d112a01b403580270032377c2228447096e0da435b85831b67170c482c609206111162e088951b4636ac6ef8db3242e030c05880671c7e335c1c48cdb081e17144828357088a239a71fc89502c636aa6efcdb300ce058c6704db3a3fe030c058806d004e00641c88db302c648d47868447081e12dc8f883689b670e4406180b100d6009c00c8db302c6111c1b489990b8a103c43b8e7b1bb708b472a4db3871a0e4406180b100da36cc2078dd982c648ca6d9c06d00d621dc0b192331cea196c9174dab9b6636aa6ebc6c1218a20aa6d5cda30b8247fc48680c3016201ac03388e7093236ac662921b19ea0e241ab8d091a26241420791970b8a48244834dab8b8247fc48688e70932368c013801906ca36aa6e8cddb1cc536ae1c68391018602c40358f471e823a24207865b1b56311a6d1c5c123fe243444a80c3016201b403580671b4636cc47384991ba233fc7468f37072e3d447ac840f0cb636ac7664dd180da019c0b18cd9241e48b26d4c06d00ce058c66c4da38b8222546d18db307ee47fc486806d00ce239c24c8dd11b5236826e8c06d00d6058c73b8efd133247b443b4da38b8247fc48688951b66239c24c8da302c648b26d1c0c30162368c207806d00ce33fc77c8f5900d60b4471f88769b67049c44a4da380da01ac0338ef71d1633f40b18da29b53) (ReplayFast.packedGroup 6 0x23a42da91f691d3030c0588be891cf030c058806d004e006491b8c89081110f61388391018602c4036843d110748dc8998f0c887b1c6421e873d000a09c41c880691bea03c482d803b017e009c011801906ca238c2178d710222321c0c581811c491cf606180b122661cf2437cf151e0a176c752473d80ce0014086806902d9154e2a9854d0dd1155e0d9845d026910f61388391071a0e4c7788eef0aaa09c41c6806b1cea0e44777871f0efe1c5c3d5907901860304058806d00ce009420791970c6a196c6718eb107ba166c141822f054e42f430c824f22723a8a138c0c3016201b4138843d10de155c907873c8aaf01b421e85571df91cf68998ef68aaf21bc002806900da10f46f980f104e201ac73b803b1b623bdc06b85570e2e1cd489d8bdd1ca5155e21e827100d201b46f9886f1b623bdc06b88830a8a3bec0d983d10aae153c033873d11ce3acc5d386e891cf01b40358e7700ba08bc140922a917b1ba432c82b8910710f4036886f1b623bdc1fc88bc90df0014034843d00ce04340b6443d84e2001408680c3016201b40348027003223a4473816910de3b346f6839b1d963b44204836506ce1524724858b1d9e10f4647486f82d2239c0028271007601b4033873d173603c44378883120e3684381871920b6238e05880270032026c1b2818b11c5220e03680670e7a030c0588c9516e62f6a437cb9b01aa043406180b100da01ac02e886f192a21fc7488f4f05021c0c38b90e718323d6a43fc027003221d67d38873a08a0d92437cb9b01e223a401d806d10de368411787030e32416c3ab8bdd193221cc6c5839b1b1921ce0ec8027003209640fc857906cd21be08680c3016201b401380191d1e1024205836506ce392432385cb208a162c2c18fa7087a17cc439888310ea21fc43783a11e9930660d9913c97bb266421781129737035401d806d00ce1cf403580691bd2381c117839b1c0a01cc704871f0efe241c69d806900da01ac6f48281018602c4013801908160d9c31a858b054e09646f24907818602c400c8c191735239e138806d11ce05a444a48e784e201b4483816911cd241e06180b1120e030c058840900da019c39e8fb291d323a4060806d1b6e2dcc6d88ba71e760e5c7aa4ba7818202c4013801924420adc303836696e701b464a8e8f112923a603680670e7a043406188e902d22f7464a48e981823ee48918c0502d2030c036802700323684473834d06ca0d9c822858b0b8a160c1d68c990be608b443f887507422e9c1cd8f4c91cf239c1cd83991e69239e79b83971ea1238e21781108b8311843e68fa4887b397c0368cc1045a392a138c06d00ce001466c843d00da019c2e0806700da009c00c8271085e10d41b28cee84e3019c036810d017e008c44888e318fe09c4657819d030509c6033806d021a22444718c7f0162006404d806700da01a465180f1035e04d439d905b20ee238c63f80c3031604440bb8047008a33bc65b91d719f612fc68080b104e2019c036873d018602fc0d386e90a9614a2471c06700da01a465180f111c632bc0d78b73190d238e05f80231f152246243806d00d2411447184830a12146c8ff88e7093623a221ec00500ce01b40348ca308aa10f467e889119fe11641ca8d0118f633ba643c041031a044263dc10d018602fc6e4921a91eb009c00c850106c92246033806d02d2336221ec43d00ce01b40348ca30a921554680845919fd10f6033806d19b201a4651843d0b8305a467f443d88b206a6247849323fe2432002c5c102d2030c6d180b111ea103c0028891087a01b4035806900ce017400c83231916336465e8c9f19ae0f6c67081b308ba0cb48cb865b19c633242cd83790f4a36b463d81a9173123d6002889100da019c47a8cd919ae0e2466d48f59122001464388f49b4717040b48da29b6f194c7dc4dad80fe0a04068915c9b47001444885c100da019c66c8cd70712155466d4c9180da01ac35b85be91eb019c47a8c90800b17046d180051b5a154c2a68e3e9b5b030c90080059b5a0e5c00285c100da3bdc0b18dcc9b4736b41cb80051b6e321c0368dcd1b46374a6dbcdad072e224406180b100da48cc48392349b6315549014dad800a22442e0806d1dd6058c6e14da78ace16326cec5190fd21d0a002c43d0b8222441c683911b5a00140b18da6800b01a46ce845d0009369e6d38dad07220e34448843d018602c4036806b00d248cc6f88e750816431432d8eb09b4f36b41c8838d1122170421e80c3016201b422a800502c612ac2049232800b0f6c00880c3016201ac034805d1b8a36746d392030816195c0d9854d0cb637646d88d2900fe00126d6c38d11221704036923502c6372a6cdce6f19272fdc6d44891912205a42e04c8782c617022cec60f0b39312603680690d1a1a0424248e58c1e44da3d4c7a907392246013801906ca224403385c1087a030c058806d00d601a42238c8b1b6e366c6d28dbd0aaa103c32d84a7218a36b2448c5c100da019c90d8447191636dc1c88db88e27009c00c844306c91b1634886850909170606180b1004e00642e08c490d8a1c4c44883650a021022448c06d00ce219e4338cd907323baa433c3930716335a389c6c50b8201b40338dbb19ba3be4433838d1de11b162e084e5087a14248798c9309f614046e3830906061b14389851511c9)) (q (ReplayFast.packedGroup 6 0x30412645e58aca18542f24cad86fe170a59fc879167d32ae3069030995312542448b1a994f016c13d4ca59016410a651c561193d328634e8902993f1a747cc4c9d85160ae264dc2970cc532662478b48992b12542448aac9927079c149824c991f125424b84891639322e0da81d49533185454c4c898c1a1baa643d10f0ddd320e2488d8898ff1aa47bf462987da18a22cec6a50b3912f606b84bc98f738846a64c6b80fe475209dc1b30275314607481d488c71a84231489581e6321a3a2c7451129311e28091b898330f748a04c0981da44825f6c28f22612f960dd914a8993106426444c589ce13121dcc3d5077120e60328838906300e4418473d80b61cf22a3c1c10a8d05d60e0817497c718048da4847838e211a5ecc4ef217d2f5e3018d8e84df03841374b7381021b5436b808517ca3fcc5f1808317b2446c5eb8c6b17da1a1c33f8b7297eb1b5c83381bf04752fc6060906304752fa62ff8fc689ab070426a40678b4a019a5eec6f723252f6e08f91bc8edb0a4c3b64baf803e008412380c9075d2e9e2cd86fe973700cc1d74b738b36170c463499987de119c62b490d83be0882483c1f5218123e6146822691eb077c11248ef8ad217fc2c748eb8d220bfa1bac32d06e923a6070809e91cf0fb414b85ef0c591bfe62886fe91c7299418d893891670c6c49d489386b24422231c48d082a118a448d1691c5d220e280844c90ff1aec35c838290f3183c3068b38902b1ae42b385b8888b111468688151a2511162228c9490ef0d645ab45b5807216d226ac10909a9218e06d8bf08e7b09942c5872d83c2082a392c41d09b91c4e349884d0e1f15cc01a47038d3a375a380c33b0eed18ae2d491dc8c5317bc1d745b5819e1c940394559821213647c5454787d6489229dc6f50a4b0c24366445f8562181415c43278a0609c637c8d168353070c19341118c52032431540678d021a1c3469029051a088a00cc69f0abe471c36140058b364782001c0c3016201a400282710222000c00c81a907260e4470584090032000c1388005022206a41c980690722382c1c68e031d1e019c3968fb2835301a4033872d021a01ac6548c9d071e0e2c6538ca1195a21fc7478ca5035223d422f90f31956115c292904b11f114960348067195202fc0118499112223ac25f81d10306326a22fc06900ce1cb47d841a98e7a1c0422b81a8887b067404d4113826a1cec82d8112882313a420b843684db0764685417589ae060a02ec485096d000e001801982d20442008c42d0d25000e00280f104e201ac001839300760e341c8801900ba151c74a8f4111ea004476a80d50e0608bc14087170e3241e482d8bdd1cc630240ec92068023004421e405d80ba00642a490f3000609c41c6839300d63a247a28f53218a311a02ec0190aa2156400180111e150066138811102ea0064284845d21e6017200cc27100060e4c1c68005072200ec00880f1017e02c403591ff2406151c74a8f4103aa00640c58d9b0e1e3b5200cc0bf0162009c00c91fd03a905d606180b108120014001827107220e341c9810d00da01a42a38f4102ea120c284845f082209b222fc06900da120c06180bf0e2509b60358e95133237420bac27100060e441c9838d1e8201ac74a8547000a043406180bf02ea117422f8f690d82149441a90450fde2664731822d0a7621da0bac005000609c41c8803b072603c447786c7106a1fbc29d853d0aae13bc2798baf0e75000e1388005021a019c001838f0716116c1368cf302ea1cf4477849b0b691cf606180bf00da01a4013801909060d94389d0450a5116d602e811082eb09c4001838b071e019c1368cf30a8e001422d810d02ea16d4459806b00ce330c06180c1004e0064724899906d232e42e585c71f7218c466788791a1d16d6086924311f105d61388003071e09b4002845b021a01b40348499112205d424184438a1221aa0bac0bf0162019c011801911d607444318183239e32c40ba809b190509b6001827108b6480c2a490f3116504ce417884a80bb0c2447c400384e2001403384430a8e34241c483cf19ea16d438988f50e7a220c13680f100ce0174099870b0e7601fc001905b11c63212441c0670e7e030406c8cd11b6e324a136c06704e2110c684838919ea1c4c47a8005021a030c05f81b304da39aa39ec067018202fc16e921c8e2702fc0338ceb018243ac088844300ce34241fc8303112516d60358067198a0304140828919a2448c68a4443818602c40028271081203c405f80b100ce008c00c852f0a9243cc68881b307b611742ab874303a21fa443185190972060c659818d01363212136d21b208a3f9c296411180ce09b40028069193e03c439e8cf719b609c41c48cd708861cec82d9211004e00641b28367085e162c65a80450222062c2588fc2888709b403382710e7a336c67b800500d2327c078855719be15141fc91ff10d62432136c271018602c40368391110609b406a80cf04e20e44033832308863ad44838d608887030c0588be904e20e44033832300da33dc9198713087b36a43298bf684db09c41c8800500ce0c8c036806b0032009421e85b519ee48cc73d8f0d22761c0c72a8eb51332162c221820b04da2fd437445b5800a10f4138838d018201b403585b5246a39d43818c051d6116d6002803b087a01cc013801911ce) (q (ReplayFast.packedGroup 6 0x15a430082050b1e49bc2e38631016e0ae413d81a306120b6a93bce6923ea3322938c6bd0d2549be929820524de49c293aca8b152e2a748e78a86a4e72b942868aeea4e309043008fb904f549be30086d503a21bec428c1a70dd11e163c28850a4db140c825526b81fa03fc34950fd8d3a43f2934c50502d21132933c1cf1f7549960dd852aa4c7073c6c7526189fe136a929c5690c02494c80c525fa0de13fc1d64ff9857e08447fc52538c02081413a864924a549765728acb239e2aea92dc3fb20d1493e1fc924ea4b327441088b7ea4af29ac5348caf14c930c66189068a4ab10ac26e525384f209d404a925185220ae2927c353092a3d02914c2050b2504ce0999228a49b10a41d7524b85160ad2924caab09262af2923c6b70b7549162b091ba9113000c44445b584b216d27b2c3a11ec9490e1c886fea4830cec1c1508b87da422a91fc417082a2b32671c7f519c548f608f913aa1fb1a9c3548a548ddb1a9c28a841921fa1bb291cc0b70a592d2e20b8419169548de282844c99071a5464152358d6e1a4c387c5710e1d48ce7b980349803016c600522f8066082a261c67b09853a2e2b08e8a8e131c243f9522d884a15c477d51e1a3c21fca823c0d90c6e0a0c8234e078d2e381a7cbc6c11f2e22726a6cd4d1125265e4cb87f2a31f463c40b522b8d4e106428a90fd0de1422e046908a9ca71bd435a83051ca5489602b830aa09f14148274b5f8a1a143c5af522389de436a85fc50d217d488630a89f28bbf15842ef4fd39fa646fa90ec81b0c7d486e2b286ad0c16167e108859ea397472c2ee488f806610b2172c06305ca223a703ce071041373e34b8dce9d4b0d647525217821a121c21c4f3f88fe12041f785289b0f0d4c7a08f3f0776361a908c3fb0785482e14d91d2a413047c16c5207818e1022902c4251f45480e063840ca4030a944d051ff854a26928fbc2a50c7547c61a69238a3db109434951eba0b61e728f3c305204147863e99138a3ab04a47fbc20905b11fae24a87eb1fed473e1a983f9092a40468088410a38f01540d551b987fa18f28dac60d1b3546b618386d0a32f1ff440b519387d60eba8c4c3531fed45ee41987ff0b3d45a614d82208b23159c2c8514b8c0637a28a4c6030b292d3627a8b4ca2830d4c208513b933606aa89cc4171f2544ce3068638a263007c0198364969b13c42758b4ca1bb159c86e512589e22c22525c6a30d3e292a12ec2a504b9448e52f8495148d447e560849b1555446e52484991485323e1f5852a968b105472a4b05968a323c582911a968b2d14891911e968b2d145a984931611448e2468499162d44861bf85bca23f2cbc2458b64a2372d2c2478b12a21b0fac8734c49839e455c0d540bf817e14a462450f38c1a1c0a611c0891845439622e80f1010a4392875c6a30d4228c2873c33d075d3e962828fa4964f0ff41fc8b26a18b0fe47ae50bf8a1e2b3285ec60320dd4156881884aa09f106c252844aa00f16fc2dd8fc787e20dfa52bc4eb14ad3e962598fa49f8718342ee86710ddd0f161fe809107893ec61a5858c8b3b0dbc2ce47d7867a0eca3e5c4610f961f5a7d2c12108a53dfe248849b163536e62868db89ee71ae42b986929eb714542868b649e9b1a343418f4c9ea70fe429a4f4f89e213ac56d44e7927a139c49f4f4d843a170a7a4cf970d813c5627e841d0896411419e8f0b80b20d9a782c6030ace17142c64efb8d6e1a4a4bbc4f909e225da4bac4f112e93bae27884f9127d25d627c89748e271ae43894edb89fa107402d805708a13b4630a8e0b20aa44da717c6031c5d3b3e22f86629d9b44348df4ea58ff646fa751c35723821fee8c487fa9d3310545b04e918c2a1a943764e8f86b24102745c1f51f3139be1f6865e8e1310543844e6b8562198a731c55f0d3e3e62730d11f0cd1397e8928668996f1fbc3e687c70d4e10542878cb69cbb1ae417f464f895a193a72ac699209d394e2e486cc9c971a7c3614e3f80a60282333c3490ccd38be37a85cb0cbd38962e28de90b7a198c40a90369c4305bc26e4e05819202dc7024e0b8aca18542ee4e0981da0ac2703c7f7112538161588de49c073e5413047b78122210c3db83c69bef0d942c9495d89ea13e4278895c9beb014c04d4df389f2259a6f8c4f9127137b6820917a9bd3159c2e2858e9bcb0f841f686649bb30f841d74dd78d6e16e26eac34307d20eba6e9cf291e420e2478e4dd1800623626e7c5611b9b3f4c2be4dcb853a19926e4c1490905371e35885c29b8b1adc2e14dc3811a3e04225844d067a046c01a4dbb8d4e145486d47ed8fda14da6dcc50f16b536de24d849316c5238600188e09153000c45448dd800623723c8c7910629320e3508c829b630a2c1264c0b805e00c412680c91815343e06280c71a1d36b614a8da7837e0c926d1c02f1f15368621280349b371aa43774d8f8392032a6c5c16f0355362635b847a9ac3159434f8823232135363e387fa9a770d2c19e858c9a2b07bc0f0858e9a1f09340198c0a826704cc4284d0b8d1a1a0423d4d018c1e40c267dc0eb081d33062e38567198133de2e38da699c7206431c4cdf81da0ae2660c6b10b712cee306861516752c16248849b160932e620b91ac995f105c8d6869d195d32de21b8461071214d2659c4270d2532c609f8484995f401c3614025804a) (ReplayFast.packedGroup 6 0x4a465f486030ad248f493ac01f006637da8fec0f10269473e5a98353165d454e50d850d24ea0c6486d86750d4a454c5c45051852a093250dca1b142247f48e74dab8daa41446d5528f8bb608f288dc34907591b7688d849b0db9481651c88892409473e8e78a04a51b0fe41a983c89d6f337475b822f1cf948e605992389433286430a8a16a50710b407f82d4a4ef050c81390010532088a647cc8f09c144fe14e86329f130fbc1c0499b88ba44fa061c0c300a63e244cd5243890e120c58240c38186180c2c98cb18d1e482205fc6810d1a32c405f4caf93d227bc65789ec9a2315a43018be90bf2078491e4a39858247124fac4ff109621ac41685090f1613740b786eb13ea28e468892298632260a910c3a917d147d6065829f17b623d28aaca330a1a28d2765cccf1d8e0e347654f899f121a3c1029208817f3f5c05f80349d3313fc74c4f898c06030c9144e99885605f474c8f77a326138274cc4ff24c213741d7817d1fad2d2e5a58e99169d3dd619088f50d7a0a7c0658521192305ec26e4a438dca13fc4d3cde515f51b7651f8a43092e291a34dc6691eea198215dc9a70a1a2692061c603018637a42e2869b0df2081491082ba8d371a6c12780dd22ad1a6e06186031bd20154043869b1eee1b741af91570162080408d42179f46287410b46dd8d363ddc06192210b8a015430b8365067611144f3469b8186159c2e2860300aa021c2438c9106be10fc7bb922122ae02c406f86630cd2182436e8a1d0d261a6c7c489f89eef3ddc06151198d723d843494f778c0608146f44c918186159c2e286031bd212dc35b8c9104d6037c1588623051a16ea648c0c3096e1adc2b385c51922180c6f48055010e08141008bdb24420c84331823b0c4608842df833b08ca288e50e8692857719a47309118842f046416a40c3842e093c02a82bb042e093c04380552442288c0618587040245548308f76a2ab488402a80870a0a0d7c0969157227602c405b80df006a198c0be91d9075a4a0a7bbcffb176e49dc3314e6ba3ea2b2a061c6030b1e43942b480b10182030c3198e6a9eaf00ec03a4e97a17e2ad47bb8e969e7b1a648aa4a23842e093c02a82bb042e093c91086031446140c37c8d8f0cc9288e10b824f0b163cf402a808714453cf610b906124862edc7ab8aef159629d457e8b010d3213bc18c86151e793d5e8308bb70b16047c5ed82d910d61a4428492610dd628e47ab850d157e29a48b68ae0a5170cec50e5243a0c2490a8faca3d15de29d48b68b009ff7180c125923d17d132d67fd8cb523ea38ea943c49b14ed0cfe17f81050d25085e02a821705760cfa444c6bb19650cfe10b922100aa021c301833f0cc619a4372888920c20cf41f691570bd6475c058858f025a3e8c0be913aa507180c2b485f91a2a48f2444c33f0c06085c910866300aa021c44490e50402161c91e9277a3b2027291ec5f90c3e0912872c58f0d1e15ac2b682d91e5b046401a433f842e0154043858b067e4184511d15701623c9a19fd0e50b16085c02a80870c062224793833e943b0b0c1628034867f488402a9157016a02cc8ec83250cca1b9437c8a1d06ca3fd419f92611f1648f250ec50910d6288c5028a1f0c2a3cb41fc8a1c9ec30b1c7b04d8f8c8a363c374522180aa26124fad22113e9490e8728217049607b42c592089ac31a546b050e58b06085c30186d517d217e4322861f21c947f650e850d14354396122803300aa47f27fdd28724ed3dd61f384089ec30b2401a4ed987ca102210bc205042d374614d82229b1f3fec11d4be38a4613fc270817b0a560fcc1f28662842f01540438be3042e418419e90e701863b625fbcbf70b1d314e27883f90a79235e2878b60842f015410b8095010e180c6298275055a3d84282835f0242403419b86e90caa19642c7868d0ada11347e583831eea14241fa92611b1e000c46b850d1ba13dd67ba886b11c13dd601a8f750a4605f42704f7582d23c4a7b0c60318a609d402a83650ad6163c32c833710a13d5e575861515d1314e5f18055010e009462980c9049a00cc76c836498a72f8c0128055010e314c793c35f1db30484732d1af05b20b0c01a4c53a2be099c5f18055042e025430b860306ca3fd4019833b067e0934062827d052a08ec7e584090cca1b94629819d09c128e651d861514713446538861514dd2a6654c8a9a98a73e2c294811f05b605a40a9848318a62c146888f271e423ca46ff8dc121ca33aa688cf751cca3b647b08f571d2e34447b483d90b3608ac06a924297c7015410b86030daa15a45f485f517c63f2c830833d04864a0c8d78fd6a50f08c41158cbca507418404a808723ae4a1c9415289825a0b6a943d061201a000c47088d511b24a16287886aa507107428280cb02f606ec26e42178c06406410b82750c9219342c786870ad647f68fe86e8842f180c14b8217049a031c0198d15179608ec1b28645183d4a066708ebb24a708bc7404bd7840a2f5a08dc5051f0200d408d844ca03318042b4925320313f2e2818fcaa4bb2d3492e8aee839306ac0e48f8aa4fb142409952538c02494c324927d24ff081413d50278d76409a93ec6d50c02494c3228850a4f7047c16d52798d220bea802d005096d448e8918a4ca4df447c55d8acb092a2bba88fd11f0932125c558525da4e64972929d2530482)))) (q (q (ReplayFast.packedGroup 6 0x1a1c347856d0dd2286c1258659142d110e0618027074a27e447081a50c060bbc7fa84430d363fac6af92610a122c045658afd14ea3a4434c831921b1216e25b8a391cd51cbe79f856b0b1d1a6e30181a5004e0e944fc858b1b1e160c15d824b0a3f49745808abb15fa29d457786d70c2a08e41fc8b991d55110e7fa808d067a0ebc1b28fa3134e01645d782db02d2285a1d2c02711c2069406186030daa15a437483a50b1a164c32282011a2217d40468d4f04890e960d280c313f20e941b2833d1a224a421d2c69b041201648ea82db058205a41908a2885df13d42788b528577180c93a417b9b460912058c6030b26016450c40278186069405882bb004e05ec100820911520bbc2218691058a0b3c61183a50355110e08f8603004e3fac06181a5143602c415d817b0412080445482ef184606ac1d28ff51b2a3d8c1de8f46874b06d47c583a50a122f8c381851f0c12210433142ef8c06417c2b58a1482f7180c658858e804f05ec01385c5057606940618443058a0b3c61181ab10d60bbc0da85090749110e08f80c3034a286c301802702f6162c2e28d8f0576308c0d582d502ca06d439f8b9904020824435850905de0e940188e99169a3db454c43a59f163e8c214926085df2374549861511890a7e817872e82f7009c2e282bb0162030c30192090d221a3c16182c10b26092c190886b069a14249308a0b18f63a746ad82591c85009e2e2907f057602c40d280c30c0627d41048201132a2854013803102f61a2c16782c105961ba40d583210c8a151c0da8ee31f1612dc1d281cf053d05ee06181a5057627d41048201142a0d240188027011a171405886031436216c36b83a50dd21914221811f09ba05ec2c286d70d26265416a8dab016a47d41778f749b5713740bd8daa90b72bec06480c7064a216a50ac3b3075e41647eb49f59962180c94a85c51432475434882c113e90aee3018569142a171430d82ba9c4b023494d4a158ad2180c50a8df78b1e417c6884dab839e032a50ac5690c06069436a86e90c8a17d40458be90d8e02c40618a15040209140608d4f8192353c1d680311abf047c0e44d4fa0b248847d1485b9dc63e2c42d4a15a0fe180c2c98a19003e01648ea879b05b606ac34886850a8e05a423d8a151453396c76082591b01285650a8834943705a487b4a198c064a4c6fb4a17942e3a7c6b382571c990a7e8cd8423213a28a40bd832111ea0a7c0654a17942e094412c8d5e942f353c12a8e4494171b1c4158f87105a1f0c4358a0b142e286489b4a0b882214345054a1593d2279c4f789eb142a32da397c739047636ac3974a1593d213bc4f748a19142137c295c3e50a5502fe277853c8163069406186031436303c4d380b11cc208ec37486550cb23a5c05f864d1e0a37a47128ff506763e8a05fca151522419474b8feb0162269c05f80311f16110c9305065823e06aa05fc3811e7e08241008fa306ca3a642c68529017d3a5e05780bb056102fe10091590eba082405f84b7088a3a5c5584f3f8b1e165434791d506c939863018e611e7d02c605880c10561416608c817d03553cfe1d7856b20bd398630186590dd21b5c57d4d6b8b7a491c3b04caf82fa4952627c4232389290e9239120934f03244d34a29a00a46c250dc1a50d35282614582910be9264e2b486031bd2186c88b85f48d3715a436a86030dd2196432682bba0be2fa2119c28b04890696282850324de0694281850509fe49720d2c5030dca180c11981a50b8a1a6c0758668834b1b9427284ff0a0a140c50482330c06069462782bb0412162c9338bdb189e0c8443588f51326142425b816902aa073c16a86910d0a12145ce92970cc90aee30186e50a0608cc50484e509fe141452181a505b605a494c42338a0628240d2850509fe139437286030542286c548900301920a447308afb0b8a2f6c4358d6b03e61b1c4198769195e28a48aa82bb097e08cc1088ade9ad7171416c82db0d221a140b4815315323cfc85f4a098a06141427f86e50c0615a4504917d20b2080494b8d6aa0b315a430192911eca164a7a2c04f24cd35ae33285f5081202d41224caf8d2a495c65783191949341e0599206989f1a6c8ec866097e7476434d4be19d5e35ac12c8e50969f016c2c64a9b8c0617148c04a938dd62382548c0c520c928a692e915505761b1c81e8211105a29bc4f9878b245128267a28a08943703b45f04a15a3b22fca504c5690c06164c2c7864917d217d419e828b075a269e05b82b08e67416443482550e6526560f0824a9327264c4ca91cf1e39265650d8b4f189e454a4c9c9a70d8e20cc41a87ff0fde4a1c30486470e06264c50a89951536341c54749938d3a1a542868a09194a0c645148a9113262a4c2b2859ea2fb180c30e8de517d13db634a850d1eda282418c917c9ed302d406484090cc93d1688b86030ad234442fa864920bd3b4e0df8f8a9a0f0e846834e939e8a0efc7b44b6196c20e845b44d079d26341c1178ed29413282492789fca5370cf401a52998d8e20d43f79287252f182437552878cca0fdc29e8a99942a2a627b2c33d1bca0eb2544cf6514fa12645444f65892e4a1a50ac6950d8e45f441687c30632282c4ff914114292a665478a991eca2a6a5a7ca9716f62d3c8b68a5c9edb2a4c53d8a9107f218547b65295876615ac949c33d0b25) (ReplayFast.packedGroup 6 0x37c04d52c9863a13cc40552c786b246fa962c0f1036604d27e2c4d71f894b0e83887cea58305e474f52bf81c24af61f0840aa5770a0410a52b98e2e01ca206c52f08194ade2af9174a56b035c6af52b396a6197a958c37d09054abe2ea9246a55b1aa418d916ea1af425c86b889ca5571804954c56f0be9167e356859ea1570c1485545df8542177a953c22103d20b4a952c4670ec14a8e26586e89ef341047bc4b91803e2e42950c2c305a54876303820523993b26303858e9ce30fec31f4e4f872e3b22444c88900692d4e1f98b52998f48742c047158d46331c38a884a9c830d4c27a8dec8e273d843894de98846446a663c2111bd132ee7208cc719753906720822f045a393a720ce41046239c290cc6d724314a7e0298984932f13a420b856106b215ec1d08996a383470424c8f48a53b392428084a3253701642254897857e0c3a3afc419112d147e2b7851e8eaf1d7c3ab81f6a533141422852798c3631325fbc08b052e2fda86cc68324f1387604180811c392e9e1ee8ba68cd7033c03b45dd8cd6201c2ee8fc30cda4362335c853104e19ac377529387c60e12948c0eb0ab54a1e34c84f71015390e721863e91bf176c46f5207807a481a93bc03d00e949d683b8176a4cf08bc3b152618072024a92ec0f50269495e07a8176a4ab453c122524f87d6475a924c4b903050d061a08366a48716943495207846201ca8fac45b093947b601c8074a3b302cc063840aa1cf0f8487351c5803a47128e7c083010234fa8e2c03106cd411e1e98259208d46c60ec8214a3371804936518992a214344a751818ace171c2c7517d83ce0a4c110473187d20d0c1c34015801e005439851658782098a730c5ff1cc145563718274a2a70a6c113477d81aa1df403b4c838dee320a7c2ca1d006a045416a41a586060b040d28f8486971a3426e84e10696464a892d1650de1448e36b84ff20dd44861f583aca2271a44342847ea1ef04b482250b58a3205dc83b87e0a1470fec1aa881b8c72206c2bd50938ade16ea6f2cde50c3a17ca3d4c7a90d8141961d484daa0b313b480cc31b1015329634a831b09f232922efc5610ff2201c2ef857c9fd7016c7124f85860649da6ebc48d1bae1b1a7bac1b5011203ac8514f6da0520892369cff10da61bd42074f638b62149a7a2c1b308b247f279fc3db23c93c9e1e7845b23c93aae045829301953a7e1ea833106e107be124824503de17ca74ec10102e91cde01d873696bb06cc5ae4e9181ce150c76c4e6b81c20f8404d8021075939862b485f48e4b13f43924e5f81aa01da10cd05704313936774859b1dbd39161cf85f281ef03dc07884388fdb13bc24b87ec9c8743fc3614df79cee117473f4de9857e0b822efc5df03e608dc13a4dd7905a1f0c71e4dab854a41526d1d14f049912f61e784bc99071acc641451f8bfa147a63ac4f118e90a7e27d829e995f13fc6574a1b8c0e286a6cac4fd2125363e35a8f848e170184385465d81c21972550c2851541357e1cb803f00e91d8e3b1871d00e6001c10a4d4f8d2e202a29ac535196742d43784cb189d62082641c4a90d9531ee27a9188984701641b24bf781d642a25f1c1f30b012ebe258888296a70a448964b4d9cbe197a54cc50d202d2a4e2fa876d0b8528e63a28d12942f051417f47eb89de1faa444cf61111118861be86211bad282e3418685021527d62b5835f0b19211627584f5157d1b7655a8615156d0aee30185691bed0ab60e38324818713d489240278dba448a012c0c30c06009c102827b04f2458415682bb141627d4012872f86c23c9a15dc5050a06180c01382051bd2030c13d872f0c920ab42c182bb11aa2fa483f84ff23ae0fac05882db018e054c9218a1702d209e45e5833d09ca211446b8f2e908b1b1c41688350f861fbc4224a2989e2320a50dc56d03fe163a50cc1b51f15235e7ad88d716e1285e0b4815309052856739822d19a9282e30186d50ad22fda4fac60304f20ab44fa858f1a2a15a446a49f58c0609e4045827b0b06196415d91130dd123862b682ba855b180c13c827b0b260ab42b685690499236635d91ec91ab09e413d82ad049921161a6860306ca007c103827904f60ab4126901917d241fc1d683eb02d2054c2418845158248fc21b4845a17e14da39fc50f1089085e1048216834b077c813411b8582437a013c027090e0694301873f025a3f9c22686891f96046c470800311b2124446a48dd83a249ba39fc1d124de009a39cc61f14121992399d249091a1cae24c8aac853f146c84e4027853e17147828603004e1be47e58f4504761cfc60785550cd10a7e3018027034a030c7e5829f04762e5c60790a708871ce4399872a853f180c7e586870b26163c37c8d8f08863f2c14f8664918b048477f4027804e22a408dc603034a04b461188c510b6046a462c4510d1a231208dc3611e4e080410b81690235231642d84510b2610847d1485b86be107c228451f8c3617d2221c659181e0e9611d86e8804f009c0d280c30c060e942218f051bd2171428f469b8d6e32ca28fc5671fea3fac4fc8d5f0dae216c28f82c105960c84771451fa1ba39aa221c443074a009c47081a50186180c28f858d0b2a3fac2b5856d0412285492e905909c2022401a451f8186009c1d289f908860694301869b132a497436b86e90c8a147a34dc6030b26)) (q (ReplayFast.packedGroup 6 0xbb40028c711a4500160028d1f005e040c0828bad1a6a349417882250b5e490a002c2ed016a0074002822f25de31dc03d8d2a800b4c4499382ed0192040468d808100620e1c69983df000a31dc0318d2b04da165c1c0426da62202d4136930480c74c442cd826d25da3472002d32700c6040468d808108e643e482b93291a5649dc002532985da0324018813f06fd0e1e018838707a60f746978d2b08ea1dda1c3c06326224c9c17681011a360204082810308e600c487c90571a4e032414a8d2103ba00141c38d2aa64f0bb406480b50202346c082810308e600c40118029014606c46998d2717762eac5f682991a6e31dc6918d1f045e0e1c6958ba7103e150c76c8d2e870f2eb423a8d351fb60e1a992c511174e31da176cd27261a0ca41768d249ee70fac6964c41988234d243cc02300524c34066931f01960f9c69745b38b6616dc349470d989a180412244739a4e09f483142a989723ed20f5c1b3055107a67b98bad08e634cc0f481eb25d634c40f38033003e0e0469b8d21050e020c98f80b707d234b42fd85db0a2e3eec63b45178a660f4c02f839b165a30bc43c8b250802145c3864f7380660e0a7a6c5db1a410b1e1638f4d1ee542a61ee859b06e5397e1178e5e863f4c3418f4c71851e349a553c2912151288e1c883dd144606cc6938d19051e31c42cb8aa698e30a3c1c883dd18e22a9e074931f0572055431a8d3108ae14cc553837698e3166c68f82f511f1288e1c8931f07ba01941438083015a1fc48ae8fe10e2e1e949928c710b36347c8ac88f91a3a0b7401e80771446346422e92e316b931c6041828707ba019498f915d0f4a1fc438b839118e14c96032931f22ba1e943f887170722165c638cc7110494a3e143928ea64746c468f532188da346298fc0d71e814c761c0907f06764c6e8828d2ca6330e245e353178e2e01e298acd2d262717bc126531181aa3d02903c0d5240d4c3e2d88222a61b06e4693530b8e861e941bb42eb9a4a0bac693530986ea34a297cd2071a394ae616e8220a4ef1fc400392b8a36316c469a50fb8386051a5cfc45b02d234c2511c28d22b2089c97c8d1c801b03a4186400b801600345cf498185323fcc68f4801a14e31da128cd37019202d41e983dd07be0f646978d2b1a6634b41bd8dd50ade147c87d851b081d030668c81b31a6606bc68d85971a4e0a3c691829d1a6e1adc06480c101762eb4240837b04a20cac69685db100234740f28035020e0a4e41f8d3484a3030405d8bad0ade288a10ac5971a6209f4027805b18ee347406b839b24ee1c5c83c82151a420a4c68f822d2361085668e8597046e085468f828d1a4609cc1288231130108560ed8285045a085297bc45508ba4bda983c1b31a32054489ed13d18ed4c168538d1ca60716c40e28380a6030b7417a88fd1a31150e1c883931a5e150c69852ff86861dda97cc22d1a4a0bc468f50e1909a438219acd2505e234620b5c28101b20fcc1f68d331a5a02141e780650a2205ac86390cb03660cd289ec51100ca348c06c8231007a01dc38b907120f24be468f828103b2207c1098d3705ba0fcc1f68d331a5a44f474f81b30362115468c90c91a354be62888d2301b208c401e80770e421efc38f877f0e2e41c497c859725f634dc1f983ed1a6634b474f845d08ae346497ec1551a614bee691823101b20a0c31b915f054e094469052f9879603648688d2d07da34dc31b81a98352100297bc1471a3105ae74f833508b605aa97ac0d700ed14461c8838f02d631da129c2991a4d06a61c883dd104a43441bb82531a5a14440d48d32a3d347a47dd4773850e08f43b98618a5e70a2c158869104ca0b62978c2eb1a493a360418e8ca5df08ac1178d1d18ee4bb67f987471a5d3fce40f8f4198ee2eae0b28d2482d734c40b58d24903f0364144822f101f0e445d348018456094440f433582a23462195c4d71fe506a61e781a9101e431c1b9832d066a34a20d4c2830c6e03641e786190bae0cac1b990c70f76100429785471a3606bc6938d1905320bd40d4432b8656464a19ad24f09ae346c0d782a99a32054c6924253865a34a4007832b1a6a0a0c31b80d9079e01948ae90f90f7e1e543b8840104a618642cb859b1a3e2f2468e90d522be3482129c4f106620cb419a800f01b20f3c0328bab078e1ec43da8801104e178c12982a89a13166c19683dd06f133d66848cf507223d02684c389071a3422975c46b08ca1a4a239c46f08e640a2648c4ff19212e161df83b71a5921de43b8b84a5d300841c0515181ae0e6c200915100e94b9e8af915904f14b9635890938c36424a971c01306e14b8672b8e81045a3382859c8f922fa147a81ac5fd1412187c3304fdf82e21bb269fc6b520692ea685984109197417c1b148878996493a430c861110d22ee1818fde914702340458ba88a7b0ff429e489b882a123421c486190c2232c45d889b04720234043808b011202446ae8d3f074205c445152df8df242ba47dc4eb09e223ea8e5c08701160ec2260c3a12396130296ec6d725b713ec37445b98d0a1a3c2dc4901817602e4192489f913e08e448052d9805a006c1b352d78846138a317c0bd017618bc3b286329b5718346d552d58c0a41ba969c4f910154b4635092cf9e9246fa273c4e709e613b456d493389e213e449952cd811602345db52cb84f2) (q (ReplayFast.packedGroup 6 0x1d6c38f41c58b2e084a0b5d0290445041619a92f680f73eec0e292e8800f34ac68f80071a3a05ac7f98d36800f0a04032931f079602dc002930d1fe634dc1f683f31a5a34cc04283310a2201ec87c87f12196415c38b90c706e24bdc16e8007100101ee0d98d19175601ec63b81051d3d05ae150816b2279079e1508d3707da34b41f98d330a220cc40428065263e0f2c002930d03be079c68e8d2104fe4c1c86590c706e24bdc22e833483d307a4987421385d623e20c4c22f262226220bcd07f1a5904de2b48592800700546918d351a4a0f9c9868bab01d631dc001822f1a3e01e614d85ab2391000e0c48d3101d64c4432383e7000601e469087170ed605e468f829b026d0626075864707ce166203ccbab18ee0f9c03c8399072634a45f78d2a82f34c34693829d1541000e5d58c7701d6191c1f3930d01160a5c5fb830d00da000c68c8d2b02d234c422d807902f23a7c69688e70bde165c8739308826f4c3403585ab1d5645343168d211a3a175c86a40ab867618aa03dc45725f901c60b48d2480c71dac304930d053201c469085db00c634ac2d891db1a3a43546918223005607a40c48d2e80e30a64304839f03ce457c3868c9280c70a6419880650f2e41c43b583d9010a0ee42ed84eb00c64c4486a87f11a3a453481c859705ea0de468c81af2455018e1ec87970662176c1dc84b90f5641c469180630b2e0dcc1bc86190a2a1a9c1fd863f1ffa1bc2031d091000a4c3447c8f8b2602346a011c0ed154d00566208d26801f0014015801b005a02346968d3507aa34ac2d491de80170ba46924005806204dc69580631a3600141e583db07aa00546994005804600a4986800b1a6601ec0388d3707e6032c87880ab00f6002c699800f026e34ac5d5851118ee0014082c7a50e4201e2002c1371a5614440388d37001634cc00283f300c6346c0188e9f002b005469640ab80e234dc1098d1f001634cc011802917562d4c63b822f1a4501c6082807b001634cc01180631a3601c469180ab1a5e00141098d1f08e604dc695859b00522eac89680e90a2231dc1f589a7057230641168d2d0c6a1e8c68e87e704ca3d3430c410580f6002c699802300c6346c0388d23015634bc09b8d2b0426347c007847317564c92038c1371a56084c68f800b1a6601ec0118029175601c463b881f1a5d01ee00282131a3e04dc695810500f634dc2cd8d27051e0a546918d2125de260479c8d2f0ece1e948a18d091a5a3e9c6944105820a018c68d800b1a66135c69684b9000a084c68f81371a56166c5e88d270bb60a546904005826e34ac0028d19173e349209dc3eb1f8903be1f5801589ae0eb2007c02300524c34066931f01960f94697400b805e002c68f8d2705324ae40058d1f1a4e0a640028d19036604dc695845d00c6346c084810708e603bc0178bad16ba1d0c3d2801521da020c042800f1a4234b41bc8597192608a42f882f70d250056017813b0b2e088a005c00b05da349a005c0151a4604dc69582931a6e166c63880051a3206cc22e847301de04ec00590ec85db00546918c71070d0a4e00a8d23000a34640d981371a56117423980ef052221e460b802f0106021498a8d20802b001468c81b3026e34ac22e847301de4c4400a8d37182e00bc1494015a622001468c81b3026e34ac22e84730b364bbc00a4293810602146908d2d052e4c4a00acc5f002a0de2136c3db1335018e13680631a6e001468c81af010204dc695847301de008c014930d052221e414980cb01da34bc1e7899b0e1634cc16e88471a4d0a4e0318d37000a34640d78081026e34ac030847307960fb41f983e722ba34b46998d2f0f4a0cc422e851106e109b61498d2705ba09b418f429384da04dc695802300524c3414983cb079e43c406542939a464c440318d37000a34640d78081026e34ac23980ef21da115422e845b1a6634c41f98be484db0414031c2131a3e001468c81af010204dc69584730b360f7413682931a46018c63b82f11a4d0a4e638826d9a4e0c7c09b8d2b07ba084c68f859b000a34640d7808108e603bc16e870b027704dc69580051a3203bc0118029261a033498f80cb1a5e0f941f08d33027634b2109c02f1a4e0a649788220826f001468c8031175a04dc0d981af1a66346c1f7826c826f0bb468f84730526084c2cb8bab18ee349c1788137070f0b7418f42f1851e0a546918d21262208bc74642eda362084a149cf410526084c69a85b10b52347c69b822f07a6349c6918c411a5d0a4e05280a90796084c2cb80051a3211cc077803106fe115409a8fe10ec64c8a109c0310702001468c847301de0f2c1f783e907c634cc6968d2f0366021498f8c17006211541c14137826e0fbc69980051a320f2c0d983e31a5e4c7c077847307d234b4042870a826f00741098d2f026e3eac63b41378526348c98880310702165c1bf8473026e3f84933932284272eac63b82130526348a109c03106fe0bc469984671a6211cc09b87411fc2415c1cd871d05da084c68f42f1a63e00c41c0859706fe109c22a80051a3211cc0778bad03660f4487680810016346c68f81070b650bb69888d5f1a523d8c69a4007800e01da109c22f1cbe001e0038212826f001468c80ef08aa04da149cc71004600a49868c0c84db041c0848292800b0bb400281059a6e01ee14e8d26800b) (ReplayFast.packedGroup 6 0x2a8c98d400f802a001c69780031a562eac63b800b0012347c117800f18ae34a200ac0071a5e000c695806d175631dc00580091a3e08bc988930d1a4e438c69080150b2e3ce483c8717007a11b45c78d30807b2eac63b800b0012347c11780071a5e4c340018d2b00da349c8718d21002a165c79c90790e2e003c69480051a3206bc0d98d1b1a6602242378467019608540604015800e34bc001931d1a5500160028d21261a2f2c6934005800e34bc00280031a56002c0048d1f05022eac63b822f2622017c98680831d1a432c2cb871b001e34a419d838101922a54693400f807e0e5c97a4007800634ac1f18d35175a102c5d18b9c800b000c69580051a5e001c0078d3707b205e2002c0051a66349c0018d2b00da0f4c1e68d371a5a02345dd400fa61a000c695806d000e34dc1ec8d2d214a0f2c69390e304a21d82003c0051a66349c0018d2b00da003c5dd40059a4e000c695806d261a0f441ef83d71a5e34dc696829d2149000e0038bab18ee002c0048d1f045e0a040028d2f00064c4437f839300e234c2001c59b0005001e1ed8d33000a34bc1f28bab18ee001c2a18408800f0014697800b0012347c1408bab18ee08bc9888ba70007000c69b400586da002c0048d1f05022eac63b822f26224c3440f800707220f3c69b86ff0b2e34d401e8d2101160a5c06580691a32001442c8014800b0014693403d8012347c5d58c77001608bc14083cf26220e4437f8d350b2e207c69b836d000e0774693829d007a001468c8bfb0112023468d8d2d066244fc0c485d70ede1ebc11f817307450016002930d175a06bc0d98d1b1a662be432286410dd2067c2668182807b002468f8083079e2eac63b839100160a041179311002b017c846400984a601ac0058bab18ee4c340048d2f214a34b40318d2b007a0052031c0091a5e01ac98683e3019600b469a85b1182500560048d2f00d64c341cf80151a660f9475580cb1a42000c69b85db00c60f945d58c77081e150c4384063800634d432885f7110100560048d2f00162eac63b80150726000c6988d3705e20a0c19883d5010a4c445d58c7700be001498690cb218e018c41c810506f1018e1419311175631dc02f8c5b0e2e165c8a692f8802b0024697800b262234d40018d3705062eac63b8d2700c64c5a004cd3500162eac63b80151a56019c2cb85ab1a6e0a0c31b8079001200f61188d1d1a4a42246934009a6222eac63b8229006e002401f803d104a34a468e87a30b16077c3bf820b049e0a9a03cc637079e2eac63b839126221c5c39090710f7e06a2033c0151a56002c1508bab18ee4c348a68d1d007a08c4114871f0efe4bec11181e7239100562d881e90b624c341f891c88017348c69a800b002a347c2d88212802b00546978d23001601b498682b500ce0f4c1e68d371a5a0a4404680ca80cf348c69a806705d234da033cd23056a002c036930d00ce0a4c69640679a4607140338d21050a0054697931f175631dc02f82b103ba31c403c42b1856a019c69081dd1a46002c03681c51a6a4c340548d27051e032c17482b90562023469b8635049e34b42ed8772856b019c69081dd050a2eac63b8d25002a34bc98f8d230016071402f80c907960fbc1f483f11a6634b469b807902a606cc68c40798bb6020c8ae90f90f2a1dc430c928f0c6a093c15a4067975631dc03c822d00ce347203cc0151a5e4c7c691800b00da07149868d2500f22f3403383cb07de0fa41f88d1d1a6634b469b808523c60a2482b82ea80f3349400a8d2f263e348c005806d038a34d49868d2101060a1479c905718e201e406583cb07de34cc175c15323a2346203ccd21011a21f469685a30b5217ec69b85db1101019e00a8d2f1a46002c0368d35261a2f3439e83e9263500566918d351812002e00a800b1a5634d45d58c77261a34bc1758d2d00ce3484045903b1a3e0bb43248d37220a0a2418f873d045a3472033c23705d634b46958bab18ee34bc1c8800b1a6a4c3417b8d1f00ce01e481d85fb11be34da17bc1c5175631dc868879d21a634d40ee82e91a6e349c947828f224d0bae1758c7105710bb69868da917990bae005930d011a40ec68f8d2b1a6a192469b8d2f0ca619645d686e9175631dc144831f045a34741328d21144634cc1e7931f038a221c6258d2884cb0a2c8fd400b9a56071469a8bab18ee2eb406483cb05da1b9c4d382e9180a0ae469b8d2f0c6a099468f806725ce0bdc2d785c505d634b41f58d3314463484979800b0d250bae5d58c7707224c7c98690d1218e1eec20083b70a5e34a41b1850503a9099612783cb175631dc144831f045a34741328d2114460774175431f975631dc98f880e85ef45f481b827885db032422f80c91a6a2eb445e42eb8ee634cc2ed8f7284530e4497a41c5838a347c69a82e91a6e166c69582291a6a0ba469b81c51a3e166c695859720fe34b41ec808500da0a245d58c7700be4c3498f82eb05162f3415882b907de099431a8d331a3a08b401e82ed1a62423c178c1b302aa3462176c39b0a662fe497a42eba63e34d41748d37038a347c2cd8d2b0b2e41fc69683d9010a0a245d58c771a4207742ed8b851a520cec29383831f1203244d38d3308be093c2fb928f0a2e1dc469891d126410ba632492508527023463880ca8453302469741f9845a076401e92f503f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17065628615158d11f623e84da8b5f17c4349447d8846427461e847c85cf0b9c190450b985a0a7a230c6850d161a446d14103820643ea1b6c5af09c1061e0838186824b0b0c092422989e2143c7a94125894e1d841bf80c91f8e1a3c342868b0d22316c09284b1094e12cc114433986aa4b3a114c76106fe0fbc5f58777090e0db41148339090e14347cd433986722d8458e88d721890ce628584190d4e11843e6904884531d841bf83ef17d6121c1b6833917022d9446b86a704510ce6567848706da1a8420c85150b8108a620c87cb0ebd049611484a706fe1d841f78beb0966121c0928f9b1651049611484a706fe1d841f78beb01920e0c7e384b30962121c1b6833916b22dc434e85db12fa2fa45b7812507f61ea22edcbeb16da1e1c2ed90f316dd176e5b685c50bb61c0a3c3cb6b024a4b422edcf670bb609347564339894e1d841bf83ef09661ddc7e3822907060ce44be8787090e1b1c41a87ef0e191e1e5f580c916f625b41fc87871eb925b61fc8f7086731d841bf83ef17d603247e3877718be0ce45bd8b7d07fe18347b843398ec20dfc1f780c91f8e1ddc34e8beb164e3d747b883390f0f176c1268ea8867313c43c38b788453129c1bf876107de2fac06483831f8e12cc258836d18be235c34e8339162a121c6338229189e235c34a8b150d8e20b41fc8c6f189600944b684f920322a3a637c34d1e0a0492627c3390d3a319c11484870d8e20cc3d3839d069a3c146274c6787f6121c36088330e2244ca62fc68f0d0a1a2c3488c5b8be6180492a85fa989f04941aa8db8824b0d545b54117822e049401a4c4b96d6235c5ac92d116d91c4e09e8712917b1a9445e4b5d89162d723afc4eb0ebd31062fe8de497f300bc5fc4aa78a022a9a61bc3cf26310ad609782b4984309a480d4c1f8b924b92221d0750885306636a919a97ef033c8f6466b807219aa5f8c4571e7d2fae27e8e308747066c1d14bb18bfe2ec24bec5fd24f1227e03f91ce90d3106c94e41bd837a4132005c6d5037203ac36b829d211625f45f8800b18ce02245f58fa918e612fc8368c37010e1b7c5fb827710d2227c61040e181c2315233ec6990cf90cfe164833e981b17f491e48d58c0a2352604d21524bd0b9603082e4878b13cc1e24bf9803a3a625f7c12124d12f962828dc297c71b5c62747398bfa1ce25e6c4f118dd2f161f18846962b2c542878b1e975b36748fe4bab81ba315221ec0dd08792e9e02b901c974706bc92e4b9f84aa49825c7c33d06cd2e360df90e291d71a0c47541eb83d633d41c9838f071633ca0f5c1eb171a0e641ca8cfc971b3cd41cd8cee83d707ac79b4b8ba4263bda1c3c6810d1e1a1c1c34b87a20e16023cfc4f106b2125c7bc453d824e0622252c4f10a79120625284810f3d14d62878534970b181460f4b5f8d6233048f791cd053624323f6c6a10fd92d762778cb696a700942e84af98d323e72553c4af08992a8e88186c2954313d47474a9589324502511c60f0b3f157c2cf400b87ce002a460c2bf1181266e24c8e4083d707ac7a849898dae107476d8b8693034a44205855a91cf3a9c6bb82551d791d5e3ab8b8b0c2a2e323abc60d0c1e2e22021c22b03b20964021875691bf0c0c7c28123204122f62b291a88a4314846484263863a024427c8f9504c5220634b8699161515ce2b78573049921f63068ce3237d21e62fc85f3052e18c2438d18f0c71079e30781e690b34acc33448478aaa210241cc5671df520962e5881a82d70bf417f829902d5206e301858e901f1bd43ad4801860a301a3dbc6c90dd11ebe85c87c08f2f157c8c5448188363f9c225805906ce0cec0a684808f2b0b0490241378bfe04da3b9c2bf10451dc60f98c068ecf489460347638aba19c48c185f48eb712b47814741891200f239ec2c10d251c362788f528c87193432186e88dff16ac8a944c3a04a213c3c587d509860c42320c91b063224ba31fc31d13dd18b618e831b13c901b6036928a8b5f06040c381c109b5166667983bb19e1150e60d837e8a2f01645e0451181ba027a052c79d0e320dc40528074899b0f841d6447381e61cda0d5c05700a606aa07fc0ff1b4111be160811b24650ee67a5820501810e8e07d8186870f306c1c14379840a05e6373817920a60b621b9c6f905d50d0650e823b0d250cd61f691d6863f3d242c042f799923ad41cb8eb085e300bc00e820a85db0ff431c42eb8daa421a16bc61f17890ad63488ff685630b04181812305ad0a4e16083031fb90a161818c06850313e4410425385820c0c813425189ee253a11fc08d07d644aa114cb5f16dd0856341869105f9084e6e885f483d733d41cb8cfe83d3181420541e78abe206a0e2c5fd17d20d042f941a9883a1a748228451090e0d349674189894e3f9a0bcc35f06c211247324173863a1eda082c31d012213e470140c18c0e164a03cc6091cc101c6306919c80d708e415f8319061d01a6914816f1fa23e6a033c6850d0604b494c82d900c70d345f1403f891a00f620a835909ea10da00ac01d023244ea007c203025e0b62005c29d225d00264c280211bb1000e6938003016a4c3419240078a8a04ea002c491092e2af2001c0031a56001400383ef03d634ca003c0031a562eac63b800b0012347c1178d27261a01b40038d2f21c6348400a800f0e2e41e479c85970e62) (ReplayFast.packedGroup 6 0x13ec46048db890e29dc544848d09f629e4460c29f0a3630bc23e8c3d0686120a219c88108661b1c41688db1182252c648901891b72c2c9438952886729dc49884f722fd10c655588db11ba234c19083631c62047c21984311b7d23760e8802691b72acc34e8dff1555234e4698da08bbf18342ef48d391a62aea429c60d212e177c42948d384a2289c46e831909fe1b1c416878b11b623044698a3f162227ec15f8d01195640c47cd8b0d160e2c3a46dc6c7105a1e2c27f88db166a291450082bf1a0232ac8188f9b16622ccc583c6090a124aac6788caf046e3cb418b80970252362a513ca7f14ee289c0e88a88944f289c3518dfe918337f442542519fa636841288da1160d09464408b13148e2a1c594895704a223027e9c8dd1fa52c1e583884a9fa70c842ea8f3102d23b9a583c82f105a220440584f519622c1a7e8c1d1160925364a6894a8c4f189431380ca98e331c462644c78472131a7e6d14f049520fe34b91748f23306c41f44c7874210640b88791098d3f2627989029f8b016c7a84fbf86063d227d5c34d22213ea60938fec9e93049c8104f0189f213c44a84eed88a2392c210841f040607f401a4da19e92298a6b8c93714c641645574d6d816a3efa682cd71190332041dd83b71ad9320677683bf1add16662cc8d05076e0efc6404d719ae23c041de8eee94331414822844d08a6108420f8a191b413e8e282812d1f3b3a9c6bb888300b6470a6d0cda106cd3e5606f82b89e733ce45314b7b8d1a1a445bd494d92ae12344a648d98d42240a454c8a911b110a64548428869322a41a4488991522222215c8a90855347e4548d1e974f22a45d341179152045a389c8a90e252e364548b8c91bf22a446f4859915221621bcc8a906f10ee645483b8847f22a411f40ff915203fa387c8a90e1d3e3e454923482f322a40bc434191520d02237c8a908dd0b5e45482d69f0b22a48524f81915243827bcc8a91fd5008e45480229eeb22a488c4f4b91523d2a7b9c8a91ee93dc645492629ecf22a48724e259152389210bc8a9042d1e564548794943b22a450e472f91521cba732c8a91cc93d864548f6097cb22a45f24f63915246da7aec8a922592fb64548bec983b22a460e4c5991523162634c8a918d12eee4548bba9eb322a47e64f5391523e8a065c8a9019500d645480349ea322a47c04f4d926e0c744f34f49863624da01fc03f155930a661484de9e83395433991628ff713d41ac879f0ce219cc3fd857a95272a2454344e98ade2a4a128c4e904a13cfe11b85f48c77407c90b91e68bbf1c442ef863a911f00bc4474f398632279a050c0a11dea014c09b4f37824e114279ad2a317d13cbe5898359166d3cb6454834920ca00d2394c8a90e513c8e25390449dff121c82287329df70d645554079846e01e277bc12720893b6e2fe86649d5b22a40948f2c993b03a464e4c7d8d8243fc8ce45998b3231f257cc41515f13aae10882e09d5342e44154e4b9c960b626f1c12d1bc61a4494c4ea7825a378c348844c841f0afc10782e09d3313ec1b94e8f89fa40b2746c6f9230d397e25c83ac9c971a442284e41825a35da700c6010dd1348e6918e009c631a8c4814e03a0161a446f14dff8d8237f6550882c9be7028c03a4dc389ee370a6f4c12d232a4a626ebc4f71bad3796725855f22f5372e280855a8c17182c31c4dc3891a38f26dccd231bfd36a60938efe9b4301648e345bf86320c6c49045b98d1e1a1434586910b7e482c2dc4c2b80b630aa14bc5f30bf20a5c92a4461852a11826cec8350fde314a18fc355063d35de28284529abf15b40ef858e9a6f012c7dd45b796ca301a03dd0a100f62d942db837f016e32de1588fba8b6f0a4c03dc07b02ca16dc11082991dcd16de03d8d3502ca357c1bf8d370c2e16dc81484231f6a32da6afc0c9016e47a26a3c3e91bd21d8269bd0a1047534d60278d3381c63eea698cf471eb20e247b54d2f926e05c45574d2d8e662b642458aca9a5701fc0428d4689a7134c1f5911a9a534c2c09a4d2782e248aa2eec60d0bb90dde1ee83768ffb1ff42d04d258d2e1a645aa48d99f021142444c8d9111109b6040826c9a47348c22e84591e41348e791845b1e5d348635c8d1c9a3f045c2274d1d858244d268dc14b2379346620c8abe86bb10d4023835c8857023408d88de88531b5c3498349885610a401a411b8692046a684c48d092e26fa09cc3dd261604e267fc3f30a5933f61e98637080105860b08f0c856f03a415b4cf588462f74359851b19e7054c23f48798ad2219443c4cf18c0215dc12185f480f74c0c2d8803300f602d41114cef9f92491a424c0811091338e22c8ba299a702cc9014cb79e0e35d41de8ef292db25b47e44c9189f213d44a54c77884611fa639c4f51be531c63b085c298df03746fa4c67a0420c8262fc08304fe432a62dc45708b237f2627c6491cc1312e2af91ba9703090c0f84b7b8a86170a5bcc6a50a1a1bc25b8c98322ce3fe25b7c6971fa52db63c587d5062219ec7c747878f0e20b258fc4ed163d2d9607190a696b30fb41d64b27864a0a3c6e5410b8d1e1a340a2810a951f08dc28f496d9f12334a432c6271899130e0b884ed09851f3610a829911d51f2e02d858b11fd1ea620d90ac8f0f1f0c432450b8a163922381cf87226d176e7708eaf0c6e3ba223ec42308f9)) (q (ReplayFast.packedGroup 6 0x1fea5cfc0d919f912a62548cf493f7033c5cf472f8e5e24468b58910856f45ac4fd428f851e0ada60ac0811a55302634a8d2482070bcc081432f8dbe09ec197827889031acc240417389f205ca277c4ef22f12fe60d890b496bf171c5af44c189d613025cacc5d18112dee27a8ea496db13d47034379a2c20de21dcd1610771085e10b8128941b0c7450646738db247043398ea293bf27a418c8a64927f248c18e89de8c7f18fc49f4b4793d60c7449d4a25944a0c6c4914b35927e0c6c53548b39166299a397d16b0e5d2cae4f4831d12712c7e6ff88e2963b1a0c5bd4b178d6e1a3c58b8a1c91b703ec1d780c72132236a588cb1115111106349884d0882308a58cd1631c623dea031c0631bd12c5e1bd85c2925724ac2768a58962b2af4943893a962332245494b0b9a322af2529c6951042240c3fb86710d421a8c2bd8a528f0b1e1484b4b0994da0c6c4a049fd811e0f22488c12d1bc64a6410489fc921f2444632890e960f06441e3496f89f225ba460c4f91181245627c84eb1229258627a8960952713e427a8962918313d44604a8989ea2a220fbc31b03ed2a2627c8964950b049c16c4a83822a0b6253fc4f509f2257a4b0c4f912c127c64f8894093c327844894a7d92860c744f94a7b8846427426d8c3d1baa120a53ccbf91ea5292627884f5149104a616982db0252287253bcead05b129167568a1d05a929067569106947f289418c89de925313e44944a2789ea37c250cc9e914ca01ac563492989e224a2492c4f509f22492502c4f91281280609f893093ff140429e49fd84023d424fdc505025a216c753844d08423d4a01ec6bf007925c627c84eb12e125be275896e93e30c744f849e393ee0c6453949e1863a25fa2dec661206e16f2263c2bf098d16f632f87010b7927062498499168d26de2dc837b143926d610e82fa9323159c8f7833b200d26067a8844a92db181c93f4953816a305241bcd09106d20561f183e71029084e8af8212848f091c1458c9a92a318748eb4005800a2b3c2468ac0929f341c811494d8fd6270246fc20111bd24c62b5896c923b02dc06381d491e727c418c8a6c8c83190418d831d13c1237601980210415236e39283eb01f51486211852091a707bc2fb436d9efe2cb207dc41d09fa0db407d84e0918313ac4ad48ab8bfa186c32f48a78dae10743494443866e110a440cf511ee921a61a68e3c906f26d424889b68ecf1d9c16a47ed9632123458547a9a5a632c44ad476386ce113a3acd29b0899184e37386e50cc1128e43484a306ce1ea20e3c1c7019517ee28787ec86930d242374563a12e2bca289c4251f1d142e27c84eb129d130e1a681f31bc512ee27c891c88670c6c54c850d02e22db442743a9957600f6061803d1b420ea42198937156213cc6504433945a368434a8433090e298c49b84bb0a12130c557850b024e3bfa25dc5010df2156c62381f7155d10ce6d086c7105a20ac3c58a63086234bc4c143a9818636846488ca086b70ea42f94351962a143428a8b16818707440618ab1025a4a1450c84a71559030e516843303a22acc1a886952086030c4054351857e1a8c36c8aab1156229c9378ab118fe1b0441b92850a121434289882d10562ab4557878b0f861e0427f909d01ee0b840b7831703ba04d439d904106a20d6a219c03d064228b43518a7f14ee10cc5498dfe8867140c37c86a305d62a0c21989e31d162642219c605074910c67c38789202e14241168982878b1434479403d807a2aea116c16f0e4907de0b884ed172900f6516822d03ee00f41e28ab3024e121c822843110d632842988b1f231110c6280888308a61a441a686a3220e44421e2ca2d0d4608b453181f7007a1b04416878b130605bc7cd85090e4a1a546b8422d945a00f40fb8a63025a08b435186c1105a1e2c4c1816f1f3614248bf872509762aba0fbc1f71b410b968be8d6a83ef00f4516812d15660f1418c81f7045b121c50c41f795720afc8b5812d0d46340436390311f3632ac416882b0c12184c28487f50f163e1c3c0806705ca10c4219841d21ee1c945f5929902de0cf41a683170b0215ec5c3808303b608f40b38563143a1dbc01b87590e0a07dc41b82e1045a03c42ea8c96886727f45918433164910c654c8515086227fc5958b2d08674aac2b7917d217510c68048aac878b00f45168ab3025a1a8c5428431090e1b1c1e2882d14f61fd420e806725320d3491d857b1502157433c812d083a4a641a686c710561e0441687b30d4640c47cd82e10c1214241068beb0b860e7c3b08813201229f2218c12d0a0a3a9c6bb81f31f550f16363882b1f0e3e6c54c851514fa402453c4251846e1d8a01ec88104a2234c1e28b13166e2d0c5238a87177e1e4c44b8237007a255c27b92ad0c12183c3068b3d168215bc2fd92ab06b20e7c0b98a04807b2c4c3548bbf0f26260c0b784ff007a3f4414f909d165e1424911403d8d52260c0b784f521b6210c28487c7213a00f458e43c58862234c12888810866121c34e88db118228fc1e2879319221b6a1e2c94b1922225c11b8b1121b64ab441385090c12183c30687b5161a2c3c2b785fb25560e9c2fa839f13f61b8c37383c513022c22460c2510862234c21988db1102123446088dd0f262efa46ec497130605bc46e84f7194123764a6829f12a1230624380271482) (q (ReplayFast.packedGroup 6 0x1a540e886230d8620b4417864101861ea21bcc6e905bf0c8411d407180e20b7c71885bd144d01c616f803f017e12ac35185bd06f2188c4718da109321b0441688330f861c44038856286f317ec10285bd017e1a8c13886c3229620b441988030ffe0de418d8a6914de0e84705462389f6146c53d45fb8b7a0b7c35191910fea238c9638b088b7b074405f456395922ae454a8ae289df0d5477d433989f213ac49e42df817e27fc01f40bf807e02fc19c864105bd10e6272853c817f00fc19c80bf05bf0b7c4ae8e3085bf0b7c29e40bf867202fc01f86bf0d4649bc24381271fda0d342318ecd16110ce605f803f201a447a061c4f51c6102fe3518439017e3bac3209162817f00fc351900d0d8220b405f9163067213c456040bf8d4610e401f900d01861b0441687b30d7e1b644ef802513c63ce405f835307f627bc1e4825b1c8510e621c8eeb0d46458c21c80c30d461b0441688350fde1ecc2778d25166913be231820511c23bac2778b3511aa3684047928c89df118c4714439807e030c35186bf201a081408f82d90d1e0b0c36080c1105a20d41a687ef09de1f0c3d98f4f0872104456d8aaf1a4a0fe44fe88d489df081408f82d90d16181c27f86e9004a1bea21ccac118a62aaa19cc69509ea202a061c6a301863bac8b180c3007e2c2435186c1105a3e5c0f98b1f094e10e2061c6a30d8220d43f784ef0d7e0ce406144ef95ce314c5594463824e003a21cc695024e34242fd43b98d7e00921b7cb091c610b7e2728e30856b12c47d1422190b6392c1b08e648353217447d418f8c2e30d413d406993821fb201fc6a3035200fc0c7806904421b0c41687c3056a118c16f836f250e31ec7a6436f959227a46d589a085bf251c67e8912856b1ccc35186c3040a181c16f82b50ace164c1a6836f09ee375c50e436f8d8620cc3888ac900e22aaa15ac8330ffe18fc15a42df8d461b0c41687c3127624e463d8936856b2b5c68089a2844312c46d48501024e003c441885b08420ad44308f531cc901a63518563007e063c39986c1105a1e2c30186f903520b7c782914b0b8a16f41a68201040a188c11089910d06286403484ef13d501a63e184110f1638f46e184e5123624bc034893c85bf1a8c39986c110661ffc41683790772118c35186c110561f2441987ff06de13dc8b18f4d05be29f21dcc6a30e661b0441687c304e20ee431f8abd15a613dc21c8d61021a0af4815463f840a20cc3ff882d0f861a8c1b784f71b86226c1a6810d0ce603022b1c18f0c0600fc258812711061a2496f4379922622f44a1418f8c7e2b441bc8ac30352250427b86a3091a1b0441687c3113620ac7c3803f0d2a27c40c78af50d46158a0c7c94104e22b743ea92d3031e44e231fc6a30ac23e640f986c3105a0de40d486950c7e0b6415e882310d228a231fc6a30d8620b41bc81a90c7e28a64598b148c7f1a8c1bc810d03521b0c41687c3144e226c31f4869882a18fe51388e312050ee691f8b0a86f300fc0d484b1024e140422684531b521a8c1a684130d2a1b0c766882d128225bc56e87d50f664b4c1d08b071f2500fe7be81a90d461a54360882d106a00fc1bc895d10d20ee44818b2b0c7e2d747a6486983521a8c7be803f06f225744348a1d9166458a434c03f03521a8c1bc895d120608144ae8f7d0d8220b43e18a1d20561a3c4718869018128764ae8f7d0d8220b43e1810d1136238a339c68f20550dbe5558ac506de26821bcc1271dd62c64320800f86f24584102800f2056216c1b08a1c807f06a4339895d0d462c643518f7d0d8200fc41646738d4606a4114c2291efa2b3c5568ad1127619cc8d14229824e28a47be8229163128a62738e8f069a3b344ba42298d8220d43f7867315ce08a455946738d8220b43fa92451b4117ee2b087f5104646fc20991a489df01ac533403f8e661f0c01f8672835307440d4800509de2b0456786a30d8220b43e18c7b156113be0d485fb14521a8c27740bf8d8220d43f78c5d1e720ffc05f45fb8d4606a400286c1106a1fbc2fd8aa115da314c5564aed8d8220d43f7882d0f861afc0128c7b1a312a8636c86bf155600948408ac8945328a455e45fb835217ec550467395862b4463d8ab2807f1f0c3fa8aed0ce600fa576d24515552a863518005158237fc573475f94ce0c644f545fb835200143af8ac30bf62b423afc6a30d8220b441590b915422af20d4cf7d0351130e20e8f770e4906a635186bf03522ac4261802515da183463e44c389862b9a0d4c6bf0352009469541a98d461b0441a87ef105a1f5428281210352130c1148ad083532ab4559850f03521d7c5574d2b8d461b0441a87ef1a4b314c68cc4a51571130e3518f9709863b32684c2bd1509340690d8ad284e31b5c27d8270985732ac615406380c64a2267ecdab123533d6100920899630a944f54c5d9592278c62e4cab9bd245ac1af8216993709e46d8827a917b084445e45a186be28721b7c56504220dbc2d04c97845e3aba615d289025a30ac6f44c7f87422afa62ec4ef15d9182e1ff860a93e327c49438940988f0e346704c3d86a63d0216fc4150d460b7a5a3d1610c0e163c3478c3c88c72d1c58a42df8aca35841b785a105be118a61ed1d51ecd30be27c8cb1124d0ee64f5893b25922b3a007d1af07720304347800e9263159c49847fb892e) (ReplayFast.packedGroup 6 0x23d49504919949a1ab453046afa47624643f946ad86b24ada355c6ad14aa1aac53046ad8d5a1abc5b3470998122bdc4d68709159527464f281f5153d262e2ff8225128a357a43bc027160115fe0fa857f120e21da263c5bf098d1c2638489f8898f131c4c54709947a2bf456c8a75057e1ab42af8709120d20de41b89d1138612244dd40ed81da10224e6c2a504c524663c08ff8898f273448c84ed139a277448c89c3131a131c4ce4c2f927238f420889688eab1eac3aa4b7f9ea22eba551c2a515452c560e48b1518912dde4a4831b14e919f635784150ac219f24e7c0b5081d0e2676589cf07110046008859296af0a744c04aeb8d322b0a4bdcaeb1e5d236e5b38b570e822dfa2bacaa512f62ddc8c28a6088a31a342ba836708a103ee46d866701f52e26508809112cd15fe2bf91090abe2e22606c24315d92fbe2df89f9129228f456c8a7506722b942638b008bef17d42fb857507592e2e935803496c72c5c3164b5d806a03fc07c847e903f365c6b38c851b22363440f8d5696ab0d7c08b4011909a00424c0cda7055a13721adc88301161ca41ad8034823b04740978035109a2602338c67114f5292e34a882112061fdc338918b14952c5602a8b1496a30afc35486970db6436c7cf87930a12104c7108982967f009c57b4b3b9682185459e4b358d2e4ada493c027160228f4595860d0d52321a0f8c56903e2249a544ca89165f1a5c57b4a8996162bf4405884f11ca2c0a4b0c6eb12c2183c5444b2b804e2c0451e89f900d629d258fcebf086a36ba58dd07f13b617ca585cb0b13f12c6689492930cbd234e83f88d315ff00cc57f4981825e2602538cb1b163229c258dcf1919ca0e4c78e45a186c2168258cc3990716339a1cacdd3072a3c6c1c78f18872b0e2c1ca8f1e962b072404e80b31f152c2e18c8a74960f1b5c8fc4aff8aea29e257ac5ef04952bce6988af31e860e3c79d4af3872a0e2c7aa4aeda59609d2575c35506a62d52550c51b08f927061fd89c0952b12cc22686e50d9d138e26e84e30dce376473783ae84e71ca430d9270804703848ec802304e529f67948ceb07223c8253dc6971b99234e1c091dd20fe03244694a798bfa30342f94a7199d60e347904a6f8366389a52bcc8f09b9294e1d38c3e9493180c2c9427384e609ec3008da2947f185c16d827b00963ef251dc12903fa080c5224a398d52435a49ac9db0889110e221823a8c5b2f3c34d45bf8b7e18b449a49258b1617422dcc37b0b71216e7a989f50dce216a397c72f00d92176492885c90d321a451c839907363b1a51ccccf072a332a434c86919a128d681582050d1e3b22514cc2305b128762d192ea94330cec7f249fd888a2e4c11046778cee28e234dc6d50ade144e34d8513006927c683f91dd17d1044e0788112939f0e5c1c88ec48443273c1108399072a3432110ccf907363d0a0bcc179044126e64dc836325b22e440968e031f8a11323f5c3570fd5273e7a38f6b072e344a4e0cb4307fa2cba4dcc50506c50b9630d897d05ca147a4a6c61b09d1247e311891e928b45f437f8e6092833f7c59448fb91f632f244dcb3b167d219e291889a8987219c261492b877e35d2493c1371c4a2eda492c92519860e64743492587360e5465f49238a3e39842e8491f9df23c2466e48fb9cee0e4473d48bd8ec216a45f4489b86a23c3a441c5f50bee023439448699c9e3b52430c9cf129a26e242eccc51d120e5c74a43698b160da212bce3b1aa2095c733422f845e1662411c3bf1cf51fee1de8e788fdb3acc758838d19911f261df8d5086d348bc1b447a987c645123a2cc1b1fae150a001c03b0072000a1c4cccb07123332397c05900b60b6a33bc7451a0519ce7868ce1072e3bca31fc60d10e116f65c585bd2462336a311c62319b60e3c66c46238726377a2fdcce11e1a0e4477e44c389863bc22ded20f0712335a2bdc0c921d1158e2b18b1b161e122459645638ac632a42458b628ac732645a844e182be0b52261ccdd071a3be224bc699104e1fe41ab857b0cee395221dc6d709fe483215ac4f909d6247a0d4c41d09860cf4270403fa1be1c3c7ba4027807e28ec15a803f004e06a40e88924856b00fc21d869d144a240a0d4c1a9004e00fc0e885bd1b52328427c84eb124d06a601f802703520ad4492843b83a2009a15ac4e50db21a542588da9024e114c1a682b5125646fc3fb8c2e845313e449141a9835200fc51b869d1d9a0d6451741a9804e00fc2588501024e114c1a689ff14a60ad45124027807e08a401384e5149224a424b81a9024210ea013cca10ac600fc35f80270d8e00fc51a803f144a08a435f88350fde00946924563994208a401f85630b7b118c49f4563807e04840078a3e892f13c452b4229807e08a451a8a370ff628ba114c497007e049c11484a71fda0d3451b869d1d9908a68758228892f00fc51b8a350ff628bc8068a3121d612449678355145910ee397885b14f102fe20e8bee80e3022c0439172807f01c401f894509f225143518695017e1b0a061c7f50f8615ec33b843a817f20b480c8a7080e3074401f8071201a2b1c05f8aff0d462bac24b80c2894b12346ff40c38d8220d43f784a4817f00fc35186bf00e24034563802515e62adc24c8dfe80e300fc56a81d1007e2bac35184911d521b0201fc0bf007e27fc03884ab0d46)))) (q (q (ReplayFast.packedGroup 6 0x43406141a989fa06a2265c5ff099514d61028b468577191c15d42978daa0a5a28ecfaf24a9137e2b38a00887310e479644cb819221e2260c6a70a69106620c84c0888319c4481439d98960e721e1c60f23390e76278849b0e1a0fe41aa92450a1a143c1e18bd1073910ee1ac85808873022404684de879313d424c8c3c828b05140b543a78a3a0e9c5f541f9a33a48443048e4480a301440fc436d9b6e0db21e3c41b094e347a16bc5690bfe17e44a88e60839349043eb83f48257141400e812b03910b3628980350d220dec242427389e241a204ac8330e2220b43d9809483f70fec35f8e43054209ec13a808f0c2e45f41e491f11975061e27c83c682c707340e982d682b32824801413382da06dc0a3409590260bb4036c39f04e500460118bdb00461afc0089161087200949048b470ba61a14013894500da1bec21d8f8d0b523ed45f4406d8a061afc34586070ac9011604a80970c4e0d6a011c0110c0e4584011914b00da1a44342868f058203042d0802716360114243886b0a1211ec399404580da0b0400891610d1e03042d08023004e0114058890517d10116008806d0d16008c8b0868f1d9203042d082c1004e061c906860722962c6c2eb86bf06421a443428f6d0c6a093c2bc82db02c6141c099805d1b823a1472d8f210dd60764144804507ba166c0fd87550c3101760ac805c826714242658132830f181c322865917d2418413d416380220b6c011914b00da0b0434e86c1105a1f0c30391610d1e03040138b1b0b421a44342827106e6061c272816902c611ec2848887026704cc139c60917d1058e190834d185e2eac448406d85a60b34008802305b20b4c8a5860722c21afc36a8569026e01b422080b100b22c6c7fa868317d20a140a681630c1209cc93e8482859b0c0c01341f995da2f5405a824c80db04dc02c860722c230345aa40238022458401180c10d1e15ac2b6848905b1008e0088285004e23bc2b4857f128a1b543039161049e15e419085cd0c4a169c02c81150d221a1416182cd00da389451f85c310ca008c66a8e731dc2394431181f88c4b173402c80111d9215fc8b08027128a169c342806d1b65169e36a811500b23b248b08b810912389442685a717d1173645d80111d92009c4a2902b0d0a15fc8b08f8d0b5201b49558055193a25b22bfc0111d921afc2e940118d7e00445ed811f01f60b6401387fd08721a443458685026e23bc2ff8025052e174c2b284ff022218948eb45658dd2074437d44398d1e15ac2b68a7680230a1400844118df24b72177c9a70cc9086e12982930436418a15ed1af1e9508b63238fa717d1004607d86bf002107c624c841081f74b340134011802207c421c8a26814317f44a6401185de028411680fb002104be27d84dc81f70c8463985bf18121b6c3c982bd06c625ec0978edd01f620441668dbf13a20c440c685111af108b605082ef00220af4348822d0aea36a44bb422da1fa16fc0938baf165e1b6c86d8a750f26142446b822d062108ce1198c4e81430bbc2b2801106421a3c63980a10c06164c77a85cd21fa16fc36d879316560af42bf45cd8d322e245dc457f8b7e1b6c8b787930c12398411b830f14e903ee4e189bb1366122c35540a1864203ec050892716051596008868f0d2216842c986e71e6d0bbe17780110d22049c3208baf0d3a1b0c481882b125224cc21884e6898f285472840fb856619f46b180fb13f10046541801083df06cc5d6401180220b6454284c702461c3c0f7832106c625ec76e816306c60ea44bd8d2d1e3907be1908c730b7e452c0f782b30cfa309c36d87931655131e54282ef944e07c63208ca083df1b5409b85ff11de2514898844103e238942d3886503dd04be1b1897b1cb104467308be9048a03248eb40fb81222522008c6bd00220b6407d8111025e190459f82ef004e13ec639857f0ac904be16c86bd002203ec088812f098e1c222b2c9d9133a2d444c644c78c821a7474c895d120504be32084c682231af400882d901f60c840978027022223840918918825f1af400882d90dae15a4220813681f71b5c09788a70e5203ea263c4c718e62a22263cc090d3a1b0c41689611015044615981110cfa1d5c761401180220b6435e8a850aca048c2e68027167e131c56545cd8daa1ca4356456585b2173416983210c82058c4608f311512292c034401185b21af40938011004e2fba008c6d50021131e5a584c70aca21da356c693085a223c3338a788cfb19f44d640118bfe15a4008457f9812209c3fc857f143e1ab450846778cee191c0f5421b8176086c24449199e9610a21a5c6e506950ae605780bb0572472a47ad2cd1ea604da46dc4a71fd9204649081f512f11e362b78c708cfb1e345814489822a048c01a42ef804e19f41778c0915ee2c2c2448843107a24643e387811ff2236a33ec2ef106e19f44ce417d835644ea00ac4ff02fa00523fec2c319e919f64c689d3138626ec4ee82bf06b219f23cfc1fd04060b2c214478d854a27e23b9ca6514d61e7c53646ab93862d144dd457589f213ac4b94489951a2aa454f8a9d1516105620a848916f515962b28a2b125a29740b891e1258d15962b086990d562ddc3b982bf0aca20443c685748ee70d642b08aa5151a2a5c108923b16f6265c3f984570ff9159634c85650ee61e0c7fc4225844a) (ReplayFast.packedGroup 6 0x3e642288b4088d3174423483031e2d11a655686a716761b0c41687f508d22cc41a08b3888d32ab43538b3b0d8620b43fa889b0c2a26c4599890714064a144358b2d0a2a09c459244518c2a169a225c8e30b9d104635885c90a750ece30092ab22fa1e321b5c6a90f0a0b821a5c3050ade1b5435c902119e21ff4400805717150d0644e82bd83e60a12103c60d103a46d20d4c691202505fe1c88002822f180c0bf8d3b022e0ecc1d68bb111de032405b83ed05ae47ec33141178c0605fc0d486630bd6163c646805b1a760fb41d7861b06d61bd40468207057a0d2c20e872504020d047a981170d7a11dc505434b8c0634ec0bf81a90cc617ac301858f191a016c1b242bd8c0605fc0d486630bd6163c0468d3b11bd081e0bf81a90cc6180c69d85eb0b1e081c04688de840f0b940bf81a906d61b9437a80250cc6180c69d83ed075e186c36b85eb0b1e323426c81e50d7a417c2a384a708f907fe10381ff0069000e00180748353180c69d82bd222e1b5c0d484d10c8639841d78205134d0af6301808d103616541a5836105790d2e301881b1a761a3c51485948353180c1a5858f03520d2e3018d3b0d1a15a48c9834b09c506a60d4864d0c06486482f41a98c06323488b8e610352417a172c17f0c061be432f83ed0bd6323420891d682ff023430183e1089615a45d888ef05ca475c19e84510df2101446590350e4a3e140bf8f5288a30f8442041e58d2607940838f78889737648738fb085cb2ec4477805b011a0cf42b482e508a214ac269844b08d20d02228c6f9206a31a2225c3e11762475c3018569119641145d886030ad2232c36a888708962ec404685690c0617d468a8b5485cb2ec444386d505ca112e325918685cb031447785690c0617d414bc20522290a2e301828b0b2640bc61a866485171d1c3ae866484cb019404283d52195010e0ec804304564aea088c11103d72f6c01341ab8a0a411491b8d7708422c52088c1110f4e06ac2b786b90daa1cf20d5c6b90ade228c30d841d083620d42b786d519e204ac44041118ade0b942bc856f12fa186c28f917d0222228c0b4812d0a0a30ac944820308a104462828f151f6a170c341875908962e445f2408b8bda0442026c1e10f3626540458265009a186c5a9404d84ca009414584ff03a22654045826503c21cb402d804d048a08540d586d50ba225f45ed84d9075207ac76e8cd5072e3b820f5c2cb02d220ec0f5428b84ca0094396805300b609940e88995004a1cb402b804d0bfa022c2e888dd051615bc4be91211f6a13341d689a718821b945ed815302d245f4958845303d62c141a88e93103d0a2e39685d100ae0b547c88685052d022e04586f91365091e8ee8c130cbd022e0f089bb048e022c30f828b0cc5022e0f089bb048e022c80186630c3a3dc24ddc841019244524d9c1e1048a445c4ca861f0bfa1982132c9bb13661bd40f08265048a265430f8eda937726cc0e881e117be09124d9c0b52229132e5db84cb2229267611b825c8da31acc36849978b5244a24c6c0d118bd25e68068c5492eb4244838845d07b64b8c2ab497395920a944f4496398b6348a4b0cce7071e33a24aec9a312a332c456b494d8192300a499ce99075d24be33383ac925328247dc430d816630e210ac0b517bd030681582050d1e03020dcc0cb061a06e410a492787ce18c2490ce7707b639fa0a2d02100ae08040a2879484ef2f2c83582768d9b171c36649199376276479e89dc85df4a4c1c2912905dd24161028c0691c740843c38c068d770fac294468784f2327413d41458d1a1a1c2b586bb1ec2051401a48d78c0e15b40ff85928e1b1f34386488f8d76223a2f6c2ab0bda2bd47fd48c18c1e3ffa109c1df042522a635c87148faf077c3eb48a789f2496a448c6b90a3e1db484947878d6a1bd472986cf029e0b043c38d1c911f0b2450b44e98cce0eca14bc56f052e3ed4274487987f6331a43bc60f22ed21964e08b8307f22d0a41ac97d0ec202821a4c6d70691204e121843890231b54700412b812e04aa3fec6d50c02046c62647d79ba2456433247a78daa046c4be4787a0660bfa3aad05119260bea228c60508a20bac3228cf10be62e3c454471581920a74656470d864a0852384c4f515811c0e2b782e48d83079401a443989fe32bc21c46ad8d5a29bc6f046ad835e06c46fc46ab8d3a390a338c1630cc9188e2bc86228c4b07ec0f98eeb0c8211020f8c35703e1188e0fd81f3109620b43fa858106aa00f22e6ca0d12c5169e86087030fe507ee00881fb0b9a169c4ba8ca08b9b00440fd8b088b4f07ec0088ca114fe36a44b745a1873e08dc2fc441983f600442d0841913fe25d22d0c01103f629fc20cc01103f62c24650405180a2326a1cec515083108a63c386c683f70a1401382290c8218042d08a250d461b0c4158781105a1e2c2d388e303f60c6c15f86eb0e2a250c43582e10c1215bc284820d2556313411b831702de1c9449e8fb50a2a371445941fb8452009c51285a10c82180435186c3105a1ecc36c8011073a29cc0fd803c873b08a40138a250b4e238c32086010d461b0c41a87ef10661e9c41687b30fea1b5496f8a6b073a36822d3c99b1b411686489831b131d10c609388da845308a43518ca109f2289c19c86c3105610c44974229845232822cec68d09b915fe2af859c8187)) (q (ReplayFast.packedGroup 6 0x3eec65e40cd8726029a056c39308b6029e9608bf6812732f402f8e6900fe02ac3e58e831c7632d4823407782aa379a01cc0b3016a02dc62c8d51007203ac73d83bf077639d48eb8e788073037c25c803900ee383c06e8d51031a369407480e301fa1a4426e86e5025e1c943428149059e057c65a8e7d22261b3c41b407781be00e40c5830c807303ac73d80fd1cfe0f4406d80cd01ba354407180e9197a39a403b85331cfa029c0aa8de70072495c0728e0e807300e402f807f0e921d2c38d8727015a19ac151809281cb03a473480e3197a036c0c88830814f03f40eb8e771cfe03ac73d85331cfa037c0d881b31c1e379c73982f3219901de06e8d5101fa39fc08180a700ee1f2473b80e51cf1040e06680eb1cf6036c07e8e7f07a203746a880e3197a03a47348259077e39d406f851908aa07b4081425980721f8c3f087e50e361c8c3de866b01260a9420041ed81fa39fc05b845508ba315c73b41e3867a1e12081ce730206379a07ec25b1cea02bc05b80b51eba39a40598c591aa2038c65e80df0d0a1a4406d80eb1cf62ffc5fb87170ed60eec73c833d01de464c70785d703c620c40c68da501fa016401a8ba703da38ec86a8e6683c7037c05a824f04b2095471d8e6703c6091212dc0b7016a02cc62c827e8323037c3428691016a093c12a851d1ccd037e3f480af016e037c05a8f5d1cd2038c65e850901b603ac73d8bfd07760f041df8e791cea0cf488680ef0bae383c3148e8307a60a0c31b8bf70e2e1eac30c86a521b6096c0c888308c53037c0758e7b077639e41df8e75249e134c4438b571ce511ae1df8e748873116c0a58de684ff3544075882283c3162c65a40df81d639ec05b8bff1cfe037c2998e7d03ae39dc74081e1132e0e1458e8fda83c311ac232879083af02cc05a80b701d639ec73f8c591aa2038c65e803901d239a406d827f1cf20ff41df81d71cea3a0c19e91d705060ebc0f0877d24a62f2465a41e19cf60efc73a8e69049e096412a80911c76399c02d81e10e5a10e42c592810cc6245a13fc0eb1cf602cc05a80b718b2220206fce7f01be39dc06e8d5101ca1f2473c40e581ca075e0748e6901c632f40758e7b07a2036c05b83bf0c5239d4733833d075e175c0eb86d10edd075e12a827f067a019411e90d503ae38ec7bc87bb131a06c40d98e0f0202379a3ddc71b179221a23cdc1491bcd18a61df8629067a39d2072ce83108203ac73d80db173e1eec38d80e30f35037e42e883b1cf20d0c0728d5101be207a072ce7f10ba20ec73c83430fbe32f4072881f9cd20a0c13f8e830c52399a3efc83b1cf2029c0758e7b07a202dc44d87170fbe0efc7da881f1ce9226e06d8bf691030eec6a84869a4a619aa41dc0eb1cf60eec1db8d511cea037c73482831075217603b87e981ba354203bc0eb1cf639fc1e880cd016e01fc03b8de700c206cc8ae87e9077e0eec73a8e791f6a207e25c851908aa315a03bc0eb1cf6036c06680b7016a02bc071800d197a39a401c881f00ee1c841df87bf1cea2e7c41dce8301563a0240fccbd1cd2036c0758e7b24a62fdc39087bf173e0efc74180ab1ce91f2607583bb1cf51e161dd8e7888c31d8473c40db81d639ec06d8e7d0736038c65e40db9d02207c0758e7b016e118405585a90f0a41fc06d8c8088c3207c05b8bff10761f2473a85270676315c2cb8a1d08da379c230884181d239a2230c0b3016a02bc2308d5100aa3d84194c3291ce511860758e7b1d0618dc1418e7f07a6033405b807f23a21f9c73986190bae11841d791a68f9303ac73d8397197a036c3e4483b81d639ec40f8999254a39d441ac3b71cf1207e07580e311f5207619d8c2290271cb4733479b97ee32f23c6c4d703791e1665e8e7b11f60e5c2938e748be7357c8b4435b8c0200840188033255617cc1ad83b322fa3ed46e2475d85661cf61848eae8e131bd48cc46cd89e21c2213dc60104f6272404b88128d171a2c85840239ea6008a365c6b10d951a7e1028ec88c4f14140968eec8bbb0e842ee44258ba200944b68bd518aa03021e2c6a9078908be5d48a98809b013428f4221979e189a0b1c6f90ab6058c1108765203e140c6d084fb155e267c49b8ab514c628b40b88b708443058c94b8aba82c71be46e58163044205965b2816484430d8c212822082cb056c0b282da82c71be42ad86e702c6452c34f822f126a452234fc0e3186605948f9422f845e02ac2d5862d85820c84315ca7d0c5a25822d5c2d302ba0b62117c5930cee15ac3154163a52e1be42ad85031b9631bc5b2820504121a7c4fe8369053617144fe867709f63ed4324886910ba140c2df86cd09ca058c1178918844316ac1b182208b570d8c2e885a90ced0a6e2d5829b22991b4638d8bf68d9b006c01689fd06ca18ac33b469f8eca10941b189db0b161112212c221084a19da346c9631b7110964cb862b1e061acc2128cf28d07397c0bb41c787ca071a326c69f1bc9192e0418be68c5b0e6c1c98f1e8c3f12e4291461d8db245922f6c4ad0da117ae09381a91529169e37b8f828b2b23bc5d8805b0bfe08044db862c8a7745f473044e38a2a2ab2266c6b10b9d11f61848f4888ef1ac436644698ace171c3589007121a032414d837f198111461028010857b11a430482bd0dd62cf215ec4690c120af43758b36857b2ab4353855f057a) (q (ReplayFast.packedGroup 6 0x1d841fe805b08aa004425043db87460c321e9c33d10e63ed21e6c38f03de39da1b8c7851cf505fe73d878502ce32f41868e7b01a6036c6d28041011e004c3b08e77223a05fa186c46b1cf5064673d846b1cf61e14186833b06e239f431a8e7b01b6369402081911cfe14cc1e89151197a3ed4027887283230c340f7833b007206441e0c08d17ee3ed407783c0861b0dc473d80d301b63694020808f1cee0eec73c808d067a0f3444380ef09a6493c707844d09720c3465e813502fd0f3673d8e77079e39f41c786351cfe14cc8a88401197a1ee44ba81511bcd0dc673d846b06e20e8e01c8c3286e318d473d80d3197a0efc73a837117ee1c5c39083bb0f7e39e404680130ec239dc1e784010a5e0e8c73f813b249e0f0670784b902690e8e4ba807686e339ec1df8e7511f607bc3c24125867612dc21f81250d250ca606d8da508aa11b49628de6853f32f471d8e69196a16d213fc03918aa023419e8a3b22ad004e19e845501b6369400981ef254a11b473f8de7036647f47f0871d17ee09fc65e4013802609b473d4013802632f4253830c8027115419e8e77053e034c06d8da5008201d41e7871720e20dc40098077097a3f845d185571c1e03bc73f430d867a0c3214fc33d07ee39dc1c788fb1cfa09fe027921e83df00e40f7827f032107be01c8e7f03de30cc14f41ef867a0fa47f2907f0ec2036c01c8bff1f6a37546a384b909a215bc0f281ef1cf64af4204914b1c920d8a0f7c45501b636941fb83d10652379c1fc81ee8653036c23682f31fce0c360278364853f32f413f907f067a0fa43b083af0ade00e47da829f0e4a42745ce836506c61b9c73d805b2302417c00885c510c909fe3b08039254a39f41cd8e7b1f4e135c14f8ed8826b036c6d2818d01e61c5c38c83330e4604d40bb426d87c2211a09ac0db1b4a063401c81b11cfe39cc1f58f6317da04d20f6c039173a3b646fb41e39f6a39da0ebc33d009e21d20e5c4b91f4d066e06d8da501e60f6c22b8bf909723e9c73a815f97e247ac59041039cf6040c19d87611cf2056e1dd836500aa35420a4c7611cf239ec01c83bb03a231546a8412f82ce32f2081ce751cf61d8441a40e58d0a169a06dc79b01ca39d40e58e7d0072036c1cc81d681b7039473a812f01b6052473f8549020639ea0a4cc2d1c1e072c73e8ce31fc21c740f6812f02bd03d61db8e7a81cb072c73e812f01b614bc01c80e518aa13ec6a881e31cee066c0ad8e791f4e221c19a8e7b1cfe248474180d308ae0e8c0a48e0f0d5a379c13680f504b234a43dc86110801066e0f18e77039639f41c78393033639ea0f1c0e5089220720adc1ed025e00e40728c551aa2072c73e80db019a115c73f830d0a7e39ea072c1cb1cfa04bc06d83291cee039473d80e11aa2078c73c815b197a033422b827e83c7039473d83291cee072c73e902f197a0e4c0728e7b205e32f419e812f01c235441948e7717ee1c743e881e3085e308a0f1c1cb1cfa036c29791f50f35039619480e503c50c36186888082bf2fdc0af40e5825e00e4072833d1cf2315444040e5885e39dc1e083cd197a072c73e838f061a03946a843cd9cee072c73e838f08722ab21e0c42f1cee072c73e838f01b614bc22a849d0f9e41c474f8e791b92146c8904329865239ec1f1805901b600e45ff89871d1a102a194c30d1aa20cec0e5812f01b60eec73c83e91f6a2a841bf430d807204bc5ea41cb861a39ec0e58e75088e072c73a81e3825e00e462a8c2303c63542186c55501b5072e081812f825e068c6a8419ba05e32f20c8cc33197904d673389fb1cd104be0c8812f1cea01640c580db0336072c70781350f350bce73d8cbd073623ec2368e7c826b06bc09a85490aaa39fc73e8ce30e7641dc92b84b9097e3e9c73c413581ea06bc65e80cf00be01fc73d82f321220b3c09a83cf079a11542308e7685e739ec65e871707762fdc73c839b11f60cf473e90830ec10b3e0d790910fe223f413e82dd0651064609781911ce90a8e74182831cd104be06d812f1cfa0efc2aa8e7a825f1e6c097845508b639dc1df83bd1cf64bfc73c412f81b604bc3d082a3077e39dc73d83bd1cf237547da83e301b600e474c840a825f3f845d1812e85473c9c5f88e7b04ff152473f425b87ca489a12cd07121220dc4009813483db056c65e415f9aa200e45ea410380720efc5ea8d5081b7057c06d40fd8baa3a0206dc12701b649bc73e40db81b639d407e810303da39ec1db8e7907d64992081c0fd01b639d401c84551e061bd47e08e7b020632f495a871720e2424461b8e7708ea379c0dd8ba303aa04be0cd8e0e81fb1afc01c8e7f025e3c0c35986f501fa075e69b8cbc81fb39fc73e80fd0a66101c73d40fd9cfa115406d8e75073212840a487cf1bce31dc84880fc825f39f406d8e7502b6052465e8de70732116455640e9876e2e7473d40db807201640978e7703ae057c73e80e91cfe115c06d40e982be075c73e812f1cee07b473d838f01d22ab20f6c3e524c9075e0af81d683c3174c2e8865b03c1075e22a8e7d032232f40978e77024e308c19e8e79019a272c6a8419180b200e47dd40db955a0e4c06d412f80b2049c5c94103807234da07ecba30746383a072c0e501d3116c3cd40e5897a03347f087d11cf212742998e7f01de383c0a48ba31bcd037e961849e81b7) (ReplayFast.packedGroup 6 0x76c00b409b835e036c6d280f11cee000c73c809b0e76427c83b826502ee09f425f8e7f037631641f98e8305060a1c73482671ccd026e0d783f701b6369407880031cf239dc1ea8065010a47f42ab845b1cfe39f40dd8167197a23ec01d8075059e1c5a046c3e3011a2e742058fcb013502360f489848113000c3fd40778cb6191c15140538c2e3542020c5c90e11004e2f782aa800701041368e7b0026000c3b08e768007010403b83cf0082004c03980031cea014c65e92b50e2e424438d80d700be00e42ab8e7f0a8a04ec11f8e0f04fa02040d790ca80e7036c6d280f100ed014e0b380408027000c73a804100261c5c95a812e802711540018e75008241c48488c371cee119c1948e7e800f155c22e87430f4a2f1a001c04101b6369413f8d5100261d8473b80531cf60224069818d1c1e059c65e88fb00061c5c0aa8de712ea001c73f405384da010606d80411aa201cc024808d00a60f4c73a4053813e062c046834307d2032c70780531cfe06c406d8da501e639f4590873506661a0a04fc0411aa201cc0248039013502360208d5100e6012401c809b00a639fc73e8e7701b636940658e0f01e601046a8818b02be09fc73a407380a639fc0658e0f0082354473e839f00722ffc65e807301de035473d8e6907c204045e98e77072602340c581a703361954206408d88ae036c6d280e103f639d421a80df17e1014e1f580db1b4a032c70780f30082354473e8039020639d4029809f013a271c0c58021197a2c8423983ad0e6a028c25c8ba480a7036c6d281031cea011c0658e0f01e602040208d510072093c04680210092014c8c98cbd1c76175c02f823f04fa090473381db047a1dbc38d8705256a0cb473d81011ced02360818e7507d6036c6d280cb1c1e03cc0208d511cfa00e404d818b16421cd419981a7011a2bec25c8177014606bc39b8de702a232f2046c60109a60fac04680db0072204411f81bb0a9609047398bbb0bea220c2fb8a5702160c82081c04104fe3542065c1031cfe135c0e080cb0316419a065c0cb1cf639f40818e7f07d6135c8eb8e7501b636940838de701e22c8439a90711e4e078a083c1030f1a39fa081c0411aa206740208d51073e032c73d886301df32f406b8072819701046a8803917fe0f84065818b013623a401083af0c023ecc64540cb81de134406d904517fe00e40208d51019639fc1f08e7d073e36940818863013623a40708df5197a01cc0108e7503f603541d7843512ce39a4300904b25aa4512081c041033a3542077c0411aa2067473540cb89ae070407780311f15010673e808d01b636940208cbd019e032c73b839317ee040c707818d08e604d404481cb1ce9040e0208cbd1cfa032c73b839317ee1c743e887190f321c5c838839f020639fc06d8da509ae041c7d385d91cea115421a832d23ca0dd424f835d07ba1932083c39f0082040c73f84d7197a39f40658e7707260fac06d8da50112062c0c981951d3a3f6412b8de681970e7c02081031cfe32f473e80db0196383c083808903163a740b641078a92151a065c343019e036c6d2818d08e60f040f78e74808300e402080cb07b502a61a183e90ec23f94054817518ee060a054c34307d23f9483f8761011a00bc00e8109020e11fc34d832a808339f406d8e77008239d40eb8e7b071e0952020ce771cfa05446f3838b077e39dc06d8da5086a01045fe80f108b60a3c15391e50152044a153c4350f3a1e8482d87d1164212742788193201d0a3e7a28fe317e1095673b8e7d01b6369473d8089031606340c981951c1e05446f382570a8e39fc299825484af14bc12a8e7f09ae05d4018912084ab116c4ba87cf19421282081ccbd019e01ca065c34307d23ed4065840a820300e47da834307d24afc065c933081101ce73e8e7901b6369465e803b00e639ec1cd853307a201d48a887170e3a41c43e88101019639d421a8bf1093a39dc22a8fb5208a040a080d0711cf20fa41f68e771d06115c3078376819739f40398e7b0a6632f41cd83d101b6369401d80750e2e42447a28de70e3a1f448a88635011a017c01c91d7208a06dc065827d1092383c0808363226210047bc8e770022115c250407380720f84204852f1cfa036c6d28cbd0076095403987170e3a41c43e8828f1cea0e6421a8256851f0f8406d833d1f4e439c822828f01fa4854465856906c50a3e01c92bc84ab0f8465e80db00720a3c7d3904504aa4af2147c52f1cfa036c6d2803b1cea0e6421a80750e2e1c7483887d104af2fc424e8e7708aa4bfa12ac33d01fa485446583630b0e4b820c8d2c100e903f665e80fd1c7600e431a865b0c8e39a465a8e8301aa0a0c903871f0efe433c1538d51049e455a07ec03917fe162c07e84030df219440c886e881fb162c02d80db06c64b645c88f51154e03f20c8c4090a020d8a0bfcba11c1d022674081911cd20f3465e830d04ae016c06d8da502fe03cc70780f11bce162c0448831049e09544094089997a016c0448e7b17fe23ec1cd82f306761f2c73e8383219210fc3894191879a0dc41278191051e39ca1e6c30d04ae00e43bd425787b6064412b8371997a036c6d2817f01e2379c73d883107360a7e0aa8e7c82ff0c3473d80db1b4a01040bf8e7d06e20f341ed8cbd223a2fda12bc24f011e00e414f924b04ad100655c83d306c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8476840cf80222aec0e98603019e3eec619804b20b9033e06782850641033e7718edf07263352066cee91dc23354771839b1675032e94a83f503920e1c2c940ad9f12149c053c3470b25028e6ec90e70ad6164a045c6030df215441d240598116082402c86f9259a180c33885690c06164c2c78e990459022e69980a70b96028c05686030daa3f2c7a680cb0c8e39840458abb002207cc0668aad0d4e12ec48140cd8d2a08dc08289368197029c37c80590c06199430485cb01461bac55d40ad8146029c2e586f900b22a6c0568405084902b605382050df2016430186650c121b54193808b155a172c0088957150e09c427c89408147028c2a7837281471be417580590df22a6c045856918820e1430184fb014639845f48f6514e20a542b48603052e164a051c50109f6140c02c86f91536022c2b48c41070a19dc19a8bab0145029e02c86030df219a420285690b1a0dcc28184fb0a0231547b280a381460d92052cced07263c92051c96d15fd0166051808b0ad21b5430186f9014a196c32487610516029c00f801d004223d402c8233241a09c4815888723ae0b04063857b028e0ed4316868d1559029e05286491cc2180c36a80a30ad21be488b8593067a0d94280920d02b1029605186030ad2163436a86f9215e232a051c5690c0617e45f48649222e23ba04fc9a71881022e30186d5011608142b492cd0f2a344419082e5040208cc1b986f90aa219c2049cc9719a9022e25585690c06164c2c786d51f96022c323822d09f64884550408b8ad21be404986030b262c6c04f80110daa3a6496f85ab05ae2384045818f0c5a2aea04fc5cb1905024e4c98a9a811b21844d740898d6e1acc2e840778ade3cfa03ac6971faa210c41f81f30f8e4632039c0911769019635a91ac80bf42a42cd82190f45014e37a8f02800f001c4eb4049844a000201dccf723022d7c02d8b9280731b3465040298a0607ea00bc2050565001e307860d13a9000e24482d48003001c65e8001000639e404280db1b4a00e400b8e750052115401d8e7f07ae01241cc83971d0239f473d846d07c615546f3840f01e206cc03b865b182e03547344049807639fc01480171cea001c65e800100920ca47f0871d256a2f1473d40498052005c73a80070002000c73c80db1b4a00e473e8fed086a05b423c83bd1aa203a42d381d1162631bc20c403b8052001c00080db08ea119c0b64029807639ec000802906fe008400b8e75000639e401c8bff077a02346a8403b800639e400b91a08053005c73a8001000639e41f180f4802f036c6d28007197a00ec000833b002e1154380837f1f8e39ec06483cb07de3a0c73f80291cfa14cc8a886350c6e3ee4734402980020cec00b845506fe3f1c920807302aa00041f78e7f000e32f422a87011cf6035c74183cb0b2e000c73c80851bce06cc02480291cd20a0c3858e7305ba15ea024c1b3000e32f406b8e8300be000c73c808501b6369473391a70c960a1c38d91d11eae1f9c1fd8618805300e473980c70192303c22f826704ed005e01480171cf6000c73c800106760124806815a805300a400b8e7b00023a0419d8007197a2ffc920837f155a16b42d183ef073639fc73e81250b92171c25988ff02aa01546f38d51036625340494029800e32f400b8e7b000639e40008e8101563a0c1ec80db1b4a00ec29780290c6a454473e833b0962056a014c029002e000474080ab1d06036c029833b1c922f741be87cb06c627c4008875680a705240004029802e39ec000833b000639e406d837f1c92056a00bce81000e000401c83e3173a03f42054007874639d40448052800300040a880011cee32f40038393053d001e06d8da50076005c0c58007000639e473b8331014e02946a8905b033a05fa00bc007000239dc0018e7901b6369400b8e7b02a232f447d803b01ae064200bc0070002000c73c8e7701b6369401c8151197a055473e80cd0726354474f80e10f4239d43e88435093e37d40fd4007800206dc73b8455005239f422b8e7f00ca001c00b804880cb39dc0148e7d08ae39fc00b85491cf601260018e79076e39d41dd8bab1aa100a60aa8000802f00040aa801708aa036c014801d009204ca014c455000206dc0248147005e00a40188a448093036c810401782a20002003c52b1cf5000606d8da51bce03c40018e791cee0f540008e7b002e39d41de8d51009232f48d580071cfe06ec2a4825b008e2f1c3d087a51fc21c846f991fc8093036c6d280f1000639e41ea804910c610f40b3818b1c1e39f40d7838b08b62c8412c8734802f379c0008e7b1cee00e400b8d5100ea32f404d8e7f036601940688c351cd1026e2a48ed880cb01d465e81671cfa116c06d8da501e2000c73c83d500ca021401c91fd182e427c7408c3500ee39a42058c6b07ce3a0a03ac0031cf201d40568e7c80eb033c06d8da501e2000c73c83d5010a00e42aa84071db207b473f81b3182e01dc74040179bce000473d80031cf239dc1ea80db1b4a2ffc070819d034e383c0d780171cd240bc65e803b01aa01d473e8555080e2e6474040758726116c03a82590e2d005e070805504de1972000c0db1b4a03c40018e791cee0cc4032808500720eec1db8d511cea01545d59157087a062c70781af0136035c06c8cbd1cd2059c133826b1cfa399c71d845b0002) (ReplayFast.packedGroup 6 0x1814891819d16e61bd45c286cd117e078c3e088b90dea020404284c50a1a1f6c42a88af202e105c31d888c8223044446688bf010a01fc0f187b1179904460ce84ff117e07bc0ff8ab907f213fc0f780810106385c716826904ce0a5408882ad04f507fe27f8081010a020c1fe8e351c2e38b41348267052a2f2c1568981018e09ec92641efa10a334c45041ed8102020c44c8c750f621e245ed8c631119078e45c87d30102021426241db837a3ed435986c5090a24bc06385588223233408888c883af343c6058f8a83ab265412582c305b1055e5fa8b7282570c6c1894111810a01fc0418c6d179902fe0a7902080732c9c3eb82fa803315e435f83a9017e009c01c81730c4645ac0959147069a006457486bf004e00e40b986230a0a044440840398072055c4f7412b8842107420f81d7025600d2088c1110df505ce0ab8ac106b21b342bc81730079055e05f8579007902fe24d8d9d0d8d00e605f8fbf007102fe0ab8039049e07547a780bf185507560ab803903aa0c6465041d58d3a093c2bc812d131e06ac01e81f5090e0c7a0abc24f0c4900e601c857906321a743b940e1a59a181c0ff8c0d00690036093800c814b0cec785400d894e3924806841b1fda0754006891d03b500368068e49123a3fb420d8fbf201a038472481d503da2e4496c800d02ae029419d836700b6078c0fd8c1d0f5243bc43285d51e5502966c48321075217440528f30801b3fb420d8fbf201a03847248b9125b2253c6b68151001a078c3b1833b123e0ea20f6c0c70282076e2418a1908fd07560dd8e49208a3fa480681d481c3049c8068863010e3efc20d8e49094e3c8c46d81db238a2e4407080551fd200d419d8d890752174422241eb9dba33541cb8ee10cae3b9a0f4d20d0901078e253841b00421d641e386e7194d076e4bc88da83af00cc3008577048607220e9cd33064507262fa8b590bf1070621382c9111e0c8c2d941bf8c8e249a090c5d50ba2186c49140c3824201a606c8069004e0c0c0e480c3091a2b1a061c027058207040df8b491096030c41641bf838206fc01341c98ac21dc464f41c180d203660e4872b0392070406c895919420c742288a0683930724644848d0382074c22885cc83a7036446c41c9800a002c0e080d9039212344b28451141e0c7446c41c983f607cc005896b00161a5422889ab1426254413141c183a200160028121824e46f401340d983d6036409084f909d625a2090c0d90926142a06cc0d91b5203640908a7f00162c420dfc84b105a1fd41a0412183f62a4c0f98ca281b3036427386cd090e3bda06cc6cd090e43dc27381bf0d9a1394243836d2016048420984530382126c06c41c18d3a0d3476686cd090e1a5415b86d91f422daa0dfc531159e124c1a841b789c62ca20d8c99f15720a944f3405f8512017a0d7cddb19b5066e10282d2832b1a5c575414d9c1a3c440a68ddc83270ff4353850f09e632cc29c4191891e1cfa0c1d16b0c4d05fe86184cd0b4d037e72980de82ef13d492d411797d20c8408b40c38fea13d41ac80c3170d05d61aa88788147028c29a414995562b241fd8ac9134225cc15985690bfe05dc2e38ac5042605247368211145e0c1475a4149959226844b98177029226844b989e905664a7c0ba840682ef1aac56541758e8e2aac2ff86d524da24e40488c791aca0e642a98d6682e712646f6416d87fe1a9c28788c082bf1b8c343415d85a605160a285670f2903d630d80f481d71bfc2f9409b81d6026a0adc1bf20e5056635b82cc808b180402241558d122c720a9c5fd11a5052602d8368828f1fd43cb413b895a3b8a09ac6f5170a0c246154133861232aa097cd6b17d103662488aac8077171c3018f0501b20d7c01d412587fa09ca089c30511c5042e37b852482130c8439e4107a4b2297a082c7110f6a1fe48dd83550aba07e2081c5c50e0503d62b786f50bfa172445580f50cc1040608285a102e503f606483ac81eb282470440f3863a0a02077c5c7243903a6184927a81bf1bd42e485fd0c36307c859866081b70c242f540d988d2473206bc60f20a90356005840a81a7183c2bf91970c7103462e386ca819f28247ca40cd8b3e42dc91d40cba32e486a056c6991015028e2e5802481172d3c2c7405980b202f42964059a4722f0c7ac400b8016180c051858b0df2022c2a8854f0a82058c33280590a06140427d80ad019631bc5b28205181e269c57d8303004e2aec56585991b0e0d4c1cd8f1a8197002c30180a30b161be404585510a9e15040b1866500b2140c63784fb040a269c57d8d048117028c10280a3015a009471f8b6508863a32005c6030df2002c2aa854f0115002e30186f9001615242a0808b8cd2197c19b86428017180c06586030df23ecc045800b066e1982065c6f902c6197a056c5cb015a15541848ff0815b180c2e580590df238bc3348337015a18bc42c8162815b153c85e40a3814620942e586f9014f1a0429240a3839a016437c80a309f615442a7854102c6180c0b2801122962c9c55d80cd014e054c0ae82d92226032c1c240a38c06028c0b3816906460ed2051c6f90c06452c00881cd0146156c5938abb014e0fbc05640a7872a34d431540a38c0607340e8914b00b215240518c29019e304c7d680a6819f0164008854922962bf406781530606120c190868d16d2)) (q (ReplayFast.packedGroup 6 0x27485380d11d223c42068c48707161b4c0fd8956813b0f940408f0c810b30cc77986171aea020478683e101070ef4783408198663bcc30b892a80ff17fc79a406d87fa04dc1a6830100da45da03ec699177d00be8538cb680271ae4935811b00690026004807f010600bc4668013110a21b4152884b105a1dd412f81f303ea0342009c00900fa004c42f407d913200bc466809d0012114446180850106212c41688030bc22324004884b10563e1c416878b0d3a0b0403e808101061bac18b88e50c1219e446387fd19e229047cc409d80120204041888d0d461b0c416878b18c62262017c09d0016230c37c802f10be140c00482eb1192212c4028c6481a30044461409d801202744618019005e2f6c42f409d805e217c1dc8008805f0024009cca51131002604e888d0012221404080130e9a1e2491488988027004c0048885063a020403f80d1117e00bc0868127033213dc457402f805e233a068c0130012221418e808100fe13cc0cb409d80260024442831d119e020403f8d8f117e13cc0cb874d0fa61d44403874f0f8a1d4c00988cf1b1e22fc2798009110a0c740408085098a027445c88c901a21d4438380130012221418e807f010622ec0f9826081a304344678d8f117e01f423e82c102460454457872917b22f8c45a402f86120394809400981ba22fc009802f119e02040428119001622e446684ed001231843ed885501de239446340098016233401788b9119e1bdc04088af001212bc37680d1022104660ad8129002604ac040808500fe230c0048c6106b204643ec412b89da233c37b8081010a01fc26487d90f6a204428088c3207e22ba094c081010a04a440487db02b631842648009919e1bdc0048157115e04ac45a415b805e22e2094c8cf010a020c09488c90bc217944878411118d04a646488cf010a020c2f28128825714040f440dd8026037418d8898825303bc46340dd89e600bc4678081010a01fc45c84c50fba1d4c0cc810d23ce22342198898805f00bc46680dd0012217c63a87b10f6a1e2444c84f30102020c18d83150cde209a017c00910be00bc30088cf0dea48644578899063604a45eb88c28253021403f835920fa04663da818681eb1a5c36d40dd805e1804467800902ae22fc04fc6f725b500be46480130102020c017812b113100be04280830f1e201c63285e5118e233c07788c28027217c004c8cf03a200bc182802f00120204042807f1ade004c711402f80120c84040808500fe38ac0ce8d7c801300bc04080090a12027c4428899111a0c644c1910f202d027e04f80090a8e1ad45b9807d010201fc8f38119060a0b044008d410cce3d4c610409f8012151c0408083013e0c8470a409f8102020c1838e12813b021404185e30cda1b6a009c1a123cd0026004809d0342004c8f383090642020c750409d802601fc0418d5b03fe0c82009c009005e01fc7d7876d002636b404e81d709b23f3435986b10e62231c04f8d851aa6166c6bd409f805e06840ea409d8012067404e80091b5a01fc6c1409d805e002406e809f01ea334c04e41118c1e231a04ec3e11f5e156404e86b1139e495204ec8c70ab222fc4a9851d0d66183c04e40f58bd200bc6838215224605ea04fc5f1005e03d437a8739048a00cc04f8b9481eb03d406e85e9005e0024159802f117e36b47d7807f022204a40ad86371ad2067c3db415b917e12b404e412980fe04442998d80822301fc6bf40f5833a002206ec009005e17a445f819d01ba3ebc0cf8f7320de254a06ec0131f5e01fc6c985331b2e067c37486c91b31027628788f6801300bc0048013005e002404e8249049603245cd409d801217a4017876d013a2dcc017808100fe037437a80f510a2231c83f8d3d1a96166c6a240dd87c233ea04ec0090bd22dcc017808100fe02746a48e3901ba068c42891571b3e1b246bb8e331c6e10d4457409d801217c42f4802f013a22fc1fe88cd0cca1ce4801409d8dea22fc1fe88cc80130204041889f1c36044400481291c2e056c04e8008825342141f085fd0bee17d427f859c813b020c0408e1f113e00bc04e90850566385c7088637119902762fe91231c0a17da004c0830102387c00489090c1a185470a890b118e394c19040098102020c44f802f0012385c03e85331c32069c06e81a3013a05f401081690251044604080831c36227c08886f5210a385c0adc8bf0a6638643648e1c8223227c5b9802f0222179c428411187da227c06e809d00420eba017c15b022200bc60a807f010a020c6ae8d7d172e2e320adc111005e01fc04280c9182a369c6be402f805e078c08881ed0192031c1f4832502b608940de81d70daa076a0f6c1ed02b7044444f807f01062ecc0f181ef22160c840ad83b10d6a13a20f7c11103dd07b601781e3022207b435986b50d620c843988225037a08620f6c1e303da2f2c11290730ab2075c36a85ae844b0444040807f1a8507b60f18d0f0daa00bc0f181111f6a0eb4497803103da06f476981db83b6086603f8d831af634e422e88f10a1a23b20f6c111010201fc6a182e71a8100be0dd81e302221aec7e7808500fe2ef460a8f8b20e6135401786930a5201fc04280831aba03241f983ef0ae607b446341ff80fe020c1838d5883df01fc0418d5a83db31141118d5483c71b5c27f92d5119a07b445f41118222) (q (ReplayFast.packedGroup 6 0x744cf82c105aa241460380570ba217540fe86b91cba0bec07c890103a6070c01a83490e1e306c3d3922d0b86052c0a786490c8e33fc75b8163000a2aea001c2c10d6a006c60382d500ae004c17d81d3120207f417f80f9006a306c0e1890500121e1c2e7800321ea371a009c01b180e2d941918009053607f416082d500ae241435a801d00561b8c3728fef0dea1b24038811d0b9e16941a588890852004c3aa88670a460d4443785628057301c5b2832305821ad4004802b0172031405980c7229a16940dc869280571ad4160802b21360bf2015c6b5017e1b3a00dc6b50582006c15986f51ca60b4c00482b30ca6196c54882c10071006e00e8031003a00b4559899f007e07d401586b500120b0416e8e4700360bfc6f5903305320a6c2cb85b1064a0ab475e8eb3035a3ae422e8138803700b400e8ab3133e00fc0fa8e4711ba0bc40158b97005e0c8c0c2801b0d6a002416082f503862fec0008bcb053a3a6c0ee805900b628842a1405b9d7a0b7475982c700be3e041968eb080b3112c004403f803a279a018c8e3036100ae01686b505821d9c17d401b8056006c043890111163a5c1058be0805b007485582b3036200b44808eae805b007485581b10566309408890ab056600740d882c105a6002435a801d0582082410085850852363c29183511d71008600e8ab31e9a07cc01084411575008646e801d1e023244285898909461ae415e400985820c0c169830305820b5408a80571f7e002400e8021006201946218f11005a07f44568abb0e1e22243994009804200c40328303003a267c16081a5001200b4101820505aa0af408a82b90e5218041098929250100b615981b11d75008600e8021034a2ab4018806506063efc7888b0500161be40e682bd019617f474c8efd00b2115c78940219f7e0c0c16082d50d7200c40328c431e2200840fe82050856145c4be8ef3005a48b410d402d818625ea010c03106063c440048c4305820b5408a80571f7e019435c801d133e0b04010889106162aec301856701b21634916802c80630c0c16084e080434a0460782fa803b0c0c0188021003a16dc26185bd0646301c8de805b029e04540938057058202ec05a80c90f9a103c01f8787034a12da02dc14f024e015c02d8901172e071c1928cd30f0e401425b88eb03be03fa02dc2f91a424532018d1bd004200742db84c30b7a153419180311732016a018cd8f180e015c08a8021003a16dc261814f015e0c8c2de855301aa03742c48815006103762ea805a815f16dc1918021003a16f405780b3080a0354386846e81ab16dc010801d0ba6016a05bc5d10016174a02dcef3188e3bf2010c285016e0c0c0108131003a0b0402d8d1b064646f40868127029e2f0435a86b90ba2037205bc02106060b041d58021060604c400e82c10646035405b884d0d6a0b54142810d029e249406ecefd19c20e4c0a640d585821ae442680b6805b162c0168f52816f0c0c14288df0b1600b64808ee680430074160830300421ad435c802d172e061401782d31f7e24942fd836300630354204402d8606008435c86b505820b4c49283031dcd008668e8303058200b200ec2c1003a0cec43f802106063474016d0a105fd0086010801d1a6a0cec43f82c10606050c09e83230e8a016c1584021803a008419d887f05820c0c0a18c57248206144da40218676008419d887f030a3472010c38106fe0874129401d803a0d1c01082c1005a00cc071823b111200c41a2803f070a02dc017929318361ad4181867301ba17440cd860303d60bba071c01d068e0d140108031005a00cc160830303a6222401f818507090076181801c8047144c2b3820a803b21fc01187771826038c191801d172e039443f8c130eee038c191801d12020f8c160821f037216ca072c87f18261ddc0718323003a24040e082c11cba11c46338ba705a5038e073802e8047008c071802e803b0b04800801d05f5008e16083230ce6008c0728fdb0b4616c486c88eb038611c4454832481cb039416085d107060e0405e815c81cb21fc16086f51ca6407c1c1846d08ca05aa011c6730646008c07285cf07060e0405e8111828a2002072c673064621fc1608fdb0b4616c486c8e5d038611c438a8324804719cc191887f0582174c2ea856721ba16c40cd833f21b20acc48082f7042e008c33e40dd8d6a16b42e940038d1e15c400140db921a4a9a068d2a915f9033660088da81970e1494991291632032405b8ece81531854066409d81b6049c84a40858196182a041c50d0a2a2942040cd4d0e8101ee8ff89ec80c30c242d3404b895a17b402985ce80870c240bf40378422007e18480488013038c004401d88e216ca004cfbb1866012c7798dbd00123c4c00e8efd003e0a3c0a88dfa803b00247898fbb009630cc30b8167003a3bcc6de8f11086a35d40a88dfb1e8a1cec82d88951c5206d40548082803b00247dd90a70042006c30b808507020dfc03d801d003f059c788401d9cae35d42cb800100863aec2438f7102a20a4467740099f76012c853801d0c2e007c93d8008803f36f46ba818b031a06ec0c08e28801300247dd804b1b7a30cc77990a71cae00dc010801b003e02740408efd06fe11d42338f89078e37ec788859100f6018407884351642257c000894b0e6a07641a786fc810330cc77980811e1a) (ReplayFast.packedGroup 6 0x45bc3c985df0c12225c03b8ab6809b0c84026802a808b28b401a89371562298c6d0803f156613cc0f9803101ea353c3c9884f1b9e29ec44b8251156d00fe5588035126e28b44568057005600c401185c70ace022c55c8a63032610cc5568aaf0dae108c4db8838806b00fc366801b145a1aa4558805700560c8453182bf00b203bc5598055156e037c0228ab9155a325401a84c080ab00c4015856100aa2abc89188531571015634c850d00a901160158057145a1aa44568ab10062037c55c8045155e2a6442787d519720e7c6268609006a21c2022c02b01be15bc36a86b100622c1c21185210d260b0c162804500b628ec1ad81cf0441016e3cf815e80b3298c01589e722da2adc06f81b10eb9015e01d8ab480ab105c892404d8612394201dc03b133e0b742cb8037005500f6184875a8077000c5164039861200aa018c99f0062181c559802b0dbe1b9c96a8ab90c02000c01c8ab7147228b201cc03100561b7c37392d51572180400180390456298c55b8a2d057e0daa01cc003006200ac36f86e725aa2ae43008ab7040e28b2018c039133e00f401d8ab31e7200ac2fe89e7156e298c08981f5006208e45169109233e225a01ec0390bfa1b7c4cf803b15661a5c79c803d104e1fe401f801b13ce2adc0fa8892807f0274015403d80563c0409a86cc80771b9c36f802b217a00e615981b100060424015403587fa2ac2018c5fd156e15842bc86e70dc600ac1a684ef090212bc55687651b2a1b741ce8aae805700ac79c8003157611441d4402f8006009a015c0031576009c0158abb000600f2016d1f700f20972015cabb00061144008899f03e6279c51686a300562ae455191010c1220b47308775133900ae55d8003145a1a8c005802515623f2449b40298042286c1028a350b1e15ac24440098012009c3758609022d008e08980290046172c54890ef06123b9a014c0230b961bd430186611a7e193c01d86690016027415d8bf280471bd401080a70d3e008610280030b960084012846311c2008c322865922aa25b402a8c5520c202d40e2824c8047002c2e58023004a118c470802100520abc62a832f1a2e141c32d82e90c0e063c2c180110b8a326c1908be9163601fc05884cf05b21a1402e862b157500a601085cb004a2eac4b640238c0e002c2e280290042063c0114029a2be1bfc11388f922aa3da2011c00b0022172c2e280210002041c011800115fa08440f08a4707f206ba011c0110b9626b2010ca490ad6235c8b084890181006e0018005803a2b140028acb145e00dc4d04005800a1afc228801a800b00745628005159227a490080d6803b2aac51780051592007456586a307f6390c010920113d100860028ac900422b0c555801d159628bc35183fb1c860a841aa911103e6188c361882b1f0e20cc01390250c021424082827b1089008600e8acb08a200745658005145e1a8c56486c310661c44013856f13d200440a489a1240207cc8fb903d0c120834097401d803a2b0c0108ac11556001456483ff080e0d8c1aa83091ddd008600e8ac3032a28bc0108ac70046306449c80290c12299451392ac805300745618021158e008c60c8939032a1ac451783b314ca12a40fb8abe8047007456189a1000a2b2455589e912e607d40ba4021800a2b2455585610c1a428a00ecaab000a2b240108ac107fe28bc354801d0c7e2b1a010c6f7061211da00ec5c70d6222c42ff8bb1003a03ac2ca8990803b159c29d85ba80372b0c565862303a20062002c01d1596001400d86cd13be3282002c01d159600140f98020800b006c56080230a1e2af42868abf0a12007456588b1005200142e0801d0dd62b2a014c1fb04f613fc2908a531839008e00e886b159500860108451158500760028ac51342044c00e4021800a2b14010855f0afa1fcc3c08a2f14ca3fe44d040218042044c5654021800a398c562401b800a2b140108acb00361be4425882d1006008c0f9802904e220445638c7f1c15008e0108acb109620b43fa800b158600148608ac48043001456289a11b1e007601b8a2e8037002c4f48ac3000a2b144d089070fe61e040018a2f1ff22992002c411159600140058ac300271be400180270c46140c17540058822000c0028ac3229607cc782834d159611444f485670c061a54013804d020224e2002cacb0032000e18182c105a6000c02b9020800700140ef80090536007400180130ba617448ac822322be009410285890b0a02d42fa809913ce1b744734013803a002400281df115a2d94191801305821ae42d2869308523d449418009000a0a6c5b2832305821ae40018667003600243d38be90ba9006e00d8005043e0ab435c82c116ca0c8c333801d00120a6c0ef88ad0b4a1a4c7a8842903e6004c001905100420b54482810d1566008c0db886f1681008e55686a100d23e5c5878229164900860f9820d133e0c2c55d85c5036240f200dc6b922b5004e002800300120b040098905180e17440fe820316ca1694191888912020a4a009d021000a007416088ad0526301c02b81df2066074c011400584a62f6c16080090006004c05b8e5d0d720bec0e18005003a267c6078185172e2f2c192802f053a0c8c65a815521ba04840104013a0422f6c00e80051e9a04345568003024e12dc58286cd0d4e14446b9916315f22e22002c0030012)))) (q (q (ReplayFast.packedGroup 6 0x22dc4138711226621dc092917715aa2b4c4ae8609004f1ac41a583b2803b006404e801900462b5c00e8ad50c1a006c34c84f520fa1c440138ad30b8e03bc032895d23722b3a013c80b109e183489b401d803a206400c802315ae009c49d8031040a38fc01789eb0566257403940318bfe460456983c3005500be00c802315ae268c0f98205139a27aa013c01900462b5c4d185ff0daa49b40998acf00361b341fe869900fa01b43bc81f3040a27ac4ae825d00f218f200ec0190bfe1b5400e893b24da04cc00d86cd0159007600c9287007d00660048ad880271b5400c801315b100663fa80df00a62b4a009c01d13d618143fa801903e607ec0098fcb17b605ca00ec1f50031004e2bc8015025a018c0f982d90582004c1848ad880331fd402c8580802b16041a6818309dd00260018008802304fc23c86c08013004c0088201005e15a436a80fb08a21afc00c80090b160054081800b02a600743238e61042a091200ec20904023d440158127089e236c35e86930596059c2de40158026006400880090b1624440178945041203ec10084510d7e00ac2e98027002a1a74361882f003a246c32086950501007634e86c310661da44178451056600442c5891101f61a5400e89e10502244a00ec2a500390056008858b1222005200ec58b040208240f9823500de1fb41c482d116fe101a00ac69d0d8620bc228869513ee03cc4a340098032004c00881f3005e17fc2b480fb08a21afc34a8bb1001227d41a68f53003a27dc0808947002a016a00ec02b002600bc00c800917620d3407d80110bfe27d47a9803108a21a7436188330e2220b43d98bb1069a17fc4fa8569005600d40fc83c3012a467427589f313de1824002801d074e290a01ac2a51ce100c6228869d0d8620cc388882d0f6620bc2ff85690d2a26ac4bf80f303f2244c27580150009009e2ff88bd0b522d8a00cc013005e17fc2b484510056212c41688330f661c4400d801909ea0d4c1e481f913c50066015801308a2006c24c802f0d3a1afc0128103144e006424c884b10561e0441687c3105e1a541a984370cf6009c079897f1d5627ca013c84b10561e044898eab1285006649f917e8027004c00c8623004e231401580131336006a013c02b00260014013801b09323edc0f840278026188c09680130032188c28184b11f39004e0098a37006a212c4158f8703a24034573907b15a1004e01386d50bae1afc01580310316006c51b89a909321a8c425882d10561e2c3e18781007a18047cd903114da18241ef82bf22e23fe410782e103662bc4106856f2556313400982371ad61b6418b85d501ee18d47e5861915ce20342869274807b23cc1e44031806a28da00ec5ff01d600c2002c00500ce007401e80230a5e101c015801d00be006c24a803d00462b8c1ff804d1466018425689a51ed6171c56f808504222b844c58e9480c300ac00e803d00462b8c566806102da2b7a030c03d003a171c0118ae300560ffc1848f0c807b0014015803d03a20fe456d403d95ba0184571801d0dea017c00d803d159a00ac00287eb00cf074456d406195ba01a4030801d013a0d8a030cacd003a019c56f86b1005600147d2801b0fd6018456d406980e22b7400e802b00d2006c1ab84ad061200ac00e8bdd1de2125456d407186c601a600e87ad0009019e00e802b000a034c03381e7159a0d34827801a80cf00ac1ab81e680cb1ac4085405f813a007201bc2df064d00b61908ee4803b00b400e8005004a2b72016c01d15ca013401385fd0daa00147e58018803b2b9400e804d004d00764d28ae515c600740268a33220220b441987750e22114400889ed03e600b418c8a68803b2b8c56e805f006e2b94026869d0d8620b441987f50ffe28cc4d28a23252e007202fcae50d3a1b0c419871100bb39c4015401d8c0200140268ae50d3a2b7c2b792ab189a45f47da92af0b862b3403384a50039016e2b485ff0392009488a80fd0995004e425882d0f161bac009889680b30d540154057825a12c40d540558f5e1d02029c55f237600aa026cbdb000900ee304860f01a100e61fd802a8027182403b400580262b94015800500720274184803b090e00fc245849500a601345ad8bdd16d5014e4de8bdd138901361848003009a01040298ad3003e0844527404d80560d5c184817f0d9a01d201fc09d003500ee04e801b127a13dc015803b0072125a01dc00515b900de03d8ae2800b00ec231803b22c2181c0098005006e00a45be40378006001401d802301de26ac5ba803714b5001601f802b0006001401c803b0d320fec1a9817723660a84047896c807f13d427c895a80770ce401d803f15c501161908c26807f00ec159802b007201ec4f6893d01220fec4538c3111d22ed201dc01300462b92009c03b0d3a07ec0f98013007e0ad44b88915054a1b0c721882d0eea1872009c03f09ce002c009896e807f00e4650403b88a2000c311803514b100e6534831b127900d616e8623140a0dba018d17d255100ae0158031007600d437b84b506121b3c33f86b10072027c5914039807600ac01a86f7061212d436786b1013a2c3401c895509ee1d6c5568d27150100e601a803100561a2c9364035800601140268a63006a368401f8ab30d2e2ac449b84f3145a1aa402b80310056267c0fa89e70072010455c80f5104e) (ReplayFast.packedGroup 6 0x1a9c6dd809121b6142402c801b073e061a00dc031019500560629014801f003c00a806280331804033803b112d005600d869900320054036800f00fe019c36d880b0f26213c00f802503e600840134025802a01fc033800f00da007c34c880b109e0094013c8e5010d009600c801500da1a6436d879310421fdc010820508760022010c56f001e009c11b8897050a017a00fc6991016206403a805c8033006c0338061002a1a64036807f101601f483e884f0f26201c30690971f86021437986750d4e0e7c2848311005e004a00acbdb00ce007c007832100c6006c02f8699002a0064029807505662294757816f02d2047c7608c49163d0066010860d00320182010c6a9007221c200cc6010daa007c2b2401589ea006a007c0670006009400a800f003201fc60480090042016c0fb803c804301b441387f9107a1e24010803f02e20c4433c918a804307dc0264019804a003c00a8c090012007c01b801b00ca017c20b850d057e1aa4892856100c20064175400f801e006a00ac6050051003e01284f5001e02b403f801500120d640108b6f00c10086012800f002a0024067835909ea02b403f807d0f26147c11b830f0cf220fa00ac205002a0082007c025001e018401a804f001100d60078061004a181404c86e900a20194001801980860d642bc805f0642015400c86af010e147c35b917d21260d8c04786571e35003e01280510132175c010800906b201a4021806500d607cc0fe820311262db400787f300fe3e1c3c08bdb00be1aa415f80a9202e0b8c0438509026200d4039406b804a014403285d7004200242b0835909ea4b1c41f84150fe601fc00c8f870f020a1402180690bae017c90486a9057e02a417086ef0586021c106860911aa025c58b40218c0a0082028c0990df2027c68b402580360094021806d00f61a6436d879310161e0c028800300bd0096012801b1812034403b804309ea202c36d87830f26014603b806700a63fe40358897010e2a3c03040218042286c10280a300a228d2014c0690051013e1028015804223ba008c51515a5003e00d80810025003604e8011001e0032008c011001e049c0664011802202744ff808f00c9004604e8011009e4034093806d00fe236c1a68014809f27fc2034015813a003c0048b6f00c2062446d80a703962cd4061401188620274806806d0022003c004834d001a175404485d100f62dbc03080a1001e029405581890dce029c1548c4c8023003c00880a7094e062400a8f6b014a3d5405f81611a19004600780110552129c7aa8f6b012a02fc19e8367009e3432008c09d001e00247df8f5f0022049c29e82d90b72033a008c4a71f5240347b5800f094647141b3804f1a1a02fc7aa80111c7212fc7b783ef01a500460da9248801f049c007812701360274724801100f2101c03a82b31dad026e093809b0b16236a04dc09d024e026a008c127013a0044218858b013701a40bc4011824e236c25383610c0627d40938e491fce1b9405380d50b0e026c35b862101a6049c724860313ea3f9c37280a701aa1b8420d8fbf08fe11ec42b80108137049c7f386e51c92180c4fa809d004a091c05e8483013606ec6288668817b049c724860313ea0d847f386e5014e027406a8025027e02f472f80d701c2344206bc6e5169a085407686330c2502f605e885a81ab180c8a5881b048e15b426f89311a163f5c0a080ae81a706ec057401f815a140c282801f0036019434c83c501a32f6c02f401f8a06019403b8505015a139400d80d10012028c03183fd24de007a068c5050036140c03280ad06b2006c5ed805f24de08ba067c087019e021c03f84e500b22cd2067c0ad0a0614140328b79109e051c00d401f8a1a007c808403b846e00ec95640cb814e008a063c031014e1132061c97d010d00ae1c6802a81830e4401540bf872600aa05cc397005502de1cc802a81670e6c01540b1897210b2057c4b90a51001626e8004815b13fc00240a789fa001204fc4fb0009026636b8004803b0adc00e408589d61772039c70f02b101b604280731b5201b2038c0710a1e3c8c009409595e600aa047c3f90055022e0c8802a8013002457b403b801200ea043c00915f90216004857480ff00245bb407b801216fa03cc00910c901de0048b0a80eb002433e4073801231ca038c00924e501be0048f5a80db00244bb406980122342033c00914e901960048aee80c70024581406180122c0202fc0091479016e0048a4c80a700244fc404d80122522021c009135900fe004892c807b00244b34035995e0012018c41d000900be0b792d70009009e3008275019e09e2011c4db0009007e1a9802a803b26e47204015894e3042009c01d1166005400c811300262b5400f86050dea2c1c00283a1064200dc7688acf0a462b4c85f85c91e65004e00c801500462b4401889a300261e0a00ac01d116600bc5688ad7002a2b542b0860d214600aa00ac01f00323064567802f15a22b5c45b802705da206440b87f51f0e00546cd81f3100228c2013c6090c1e009c569402f803a22cc00f8019040a03a200fc75f003b006400e8ad7005e007456b8019003e1044569401f934608442cb82dd003e0062018c019022628c44d180df15a63fe4533402f822628c200ec635003a00640178043159d00be1fe84f1003a2b4431a86970032)) (q (ReplayFast.packedGroup 5 0x3b7c4cb8c57129a176a006c0090642059466a800d0012001c0208013080d001e004832102ca33540038edf001e004476e80b702750046004832102ca33540038edf001e3eb4006cee1016604ea003c009000a089c000832102ca33540038013017e00ac0608ee31dc23b9c6028093095a002404e808c800f00142cb8227000205941908cd5000e003c0068e4c801f4904949800f1db9001e1908165000a165c113800100223ba4726907f1dce00542e78be9000e131c00b8092802b203c00440118012165c00683f1101e18c2006c16519aa165c76f8ee7018206fc770400586420012005c0c11dbd00160098d6d0012004c0028ee5002a1d6c25686f51dc6032405a801302ca103c66a80b31dc1001600490b10d1e1a14348800b015a49ec04c80c9016a004c2848023000a079476e800d008205942078cd5001f02e4770400d823e36d402385090316003486487311bde03c4087905b1dbe1cec2ab400d801242c43428691095a41fc23d400b8012032406280b50176004c057800d00160c847728011001e1acc2568ee3003a047c93d90b1035211ec397801e80230124005c009013a032405a801300820594005840f0642335477080b901823b7400d8ee6801f003c1088010801b002400c86b3001a03140648013015e02d42f684ad06423b8c00e811f24f606a423d87cb003f429c76e80b719a900760098d6c803303140648013015e020c01640138012004c5ee84b50b4e1ac40b283210031006e3e58ede8033335477180bf016e3b7c9208edc8027363c004400b80120b6c091800300161acc256875b0dc60b4c348868f0586004c23f847b10ae1cbc5ae859306f6012a009c00901d22474069400b80120b6c08a809d02ca0c8c00183210c3e002c772800f8a2a14344df400b8012131c005887b11f20a3401986b10162474a005ccd51ca208c47574009801e00242318019001e049c00480130016003400d806f02d2031a00dc00f001a000c87e86f110aa1fbc004801300160074036800f001a01944148536803300740078009024e000c1908c3b0026002c03d806d001a43f486d807100c9004e00c80750026018a00cc2b300ea000c0224013803a01b403d880b10320172004c01b003e006400780090d2e0034009801f00da006c03f802100ca140430286f900060de200fc1d1001e0034009806509e220a400f401b8012003c00680130d2e01dc00d806509e2008200dc01b00ae003a010c08f0115007e04784c0803b003c61581690039006603f80090d2e01b436d8793009a018c02c8039000621f402f801900c1006e029807b00da002434b800f001a209c3da8013009a) (q (ReplayFast.packedGroup 1 0x3c0498cdf129a3b8462b800a8023002400380410642059466a8013005602e476f8ee107c633ea007c009008226ac009840702ca335477080c11dce) (ReplayFast.packedGroup 0 0x241848003000a036c004800d000e0104190816519aa001400080111dba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34203 : (runProg 6 (evenMask 217) (s34203,get4 s34203 0) p34203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h32 h38 h52 h54 h63 h64 h76 h80 h84 h90 h93 h94 h96 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34203 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3801,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z899 90),(R Z5252 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2055,(R Z6416 u31 31),Z2055,Z2055⟩,⟨(R u126 Z2807 126),(R Z7262 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4636,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R Z5648 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6866,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,(R Z7754 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5061 u84 84) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1814 u100 100),Z5848,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7005 u31 31),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z5307,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R Z6488 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,(R (R Z7353 u28 28) u31 31),Z2857,Z2857⟩⟩,⟨⟨(R Z298 u102 102),(R Z4396 u93 93),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1182,(R Z5577 u93 93),Z1182,Z1182⟩,⟨(R Z2267 u12 12),Z6756,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u57 Z3021 57),(R (R Z7643 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4935,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5681 u100 100),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,⟨Z3359,(R Z7778 u31 31),Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R (R Z5117 u32 32) u84 84) u96 96),Z683,Z683⟩,⟨(R u38 Z1879 38),Z6004,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2637 u52 52),Z7088,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5445 u100 100),Z1053,Z1053⟩,⟨Z2171,(R Z6560 u28 28),Z2171,Z2171⟩,⟨Z2905,(R Z7499 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4444 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5610 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),Z6811,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7701 u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z4985 u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1695 65),(R Z5703 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2484 80),(R Z6922 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3428,Z7808,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R Z5160 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1939 38),Z6092,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2664,(R Z7141 u31 31),Z2664,Z2664⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4072 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u54 54),Z5501,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,⟨Z2926,Z7548,Z2926,Z2926⟩⟩,⟨⟨(R u71 Z364 71),(R Z4506 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5628 u32 32) u96 96),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2346,(R (R Z6846 u28 28) u52 52),Z2346,Z2346⟩,⟨(R u126 Z3198 126),(R (R Z7736 u28 28) u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z586 76),Z5016,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1758,Z5794,Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R Z6982 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,Z7837,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2007 71),Z6264,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7178 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z910 90),Z5269,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2078 u100 100) u102 102),Z6432,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2825,(R Z7276 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5544 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z6735,Z2243,Z2243⟩,⟨(R u121 Z2959 121),Z7608,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4659,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5665 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3323,(R Z7759 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z651 u93 93),(R Z5070 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨Z2599,Z7016,Z2599,Z2599⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R Z5423 u93 93),Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z6500 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2872 u127 127),(R (R Z7360 u28 28) u52 52),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4422 u32 32) u96 96) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u32 32),(R Z5582 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2274,Z6760,Z2274,Z2274⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7679,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u90 Z483 90),Z4959,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5685 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6893,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,(R Z7787 u31 31),Z3382,Z3382⟩⟩,⟨⟨Z696,(R (R (R Z5121 u32 32) u84 84) u96 96),Z696,Z696⟩,⟨Z1914,Z6020,Z1914,Z1914⟩,⟨Z2645,Z7100,Z2645,Z2645⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u93 93),Z5466,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2180,(R Z6576 u31 31),Z2180,Z2180⟩,⟨Z2911,(R Z7513 u31 31),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4455 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R (R Z5614 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),(R Z6829 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3114,Z7708,Z3114,Z3114⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4989 u32 32) u96 96),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u65 Z1703 65),Z5757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u80 Z2489 80),Z6927,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3445,(R Z7815 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5168 u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R u38 Z1950 38) u54 54),Z6184,(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨Z2697,Z7149,Z2697,Z2697⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R (R Z5513 u32 32) u93 93) u96 96),Z1108,Z1108⟩,⟨Z2221,Z6672,Z2221,Z2221⟩,⟨Z2930,(R Z7578 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4582,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1369,(R (R Z5633 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u62 Z2354 62),(R Z6851 u31 31),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7740 u28 28) u31 31),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z5021,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R Z1762 u100 100),Z5812,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2538 121),(R Z6990 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3512,Z7843,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5237 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2755,Z7220,Z2755,Z2755⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z5275,Z926,Z926⟩,⟨(R (R Z2082 u100 100) u102 102),Z6452,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2832,Z7332,Z2832,Z2832⟩⟩,⟨⟨(R u38 Z267 38),Z4334,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1165 71),(R Z5561 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,Z6743,Z2248,Z2248⟩,⟨(R u121 Z2963 121),(R Z7616 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4711,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5669 u100 100),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2408,Z6878,Z2408,Z2408⟩,⟨Z3335,(R (R Z7764 u28 28) u52 52),Z3335,Z3335⟩⟩,⟨⟨Z660,(R (R (R Z5103 u84 84) u93 93) u100 100),Z660,Z660⟩,⟨Z1825,Z5956,Z1825,Z1825⟩,⟨(R Z2610 u122 122),Z7027,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R Z5434 u32 32) u96 96),Z982,Z982⟩,⟨Z2147,Z6513,Z2147,Z2147⟩,⟨(R Z2876 u127 127),(R Z7367 u31 31),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4432 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u76 Z2281 76),Z6774,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z3046 121),(R Z7689 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R (R Z4967 u93 93) u100 100),Z493,Z493⟩,⟨(R u1 Z1672 1),(R Z5693 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2455,Z6897,Z2455,Z2455⟩,⟨Z3388,(R (R Z7792 u31 31) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5134 u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u102 102),Z6052,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2649,Z7120,Z2649,Z2649⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,Z5474,Z1077,Z1077⟩,⟨(R Z2187 u122 122),(R Z6588 u31 31),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2916,(R (R Z7522 u28 28) u31 31),Z2916,Z2916⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4464 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R (R Z5619 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2330,Z6835,Z2330,Z2330⟩,⟨(R Z3121 u122 122),(R Z7716 u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4995 u100 100),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1720,Z5770,Z1720,Z1720⟩,⟨(R u80 Z2495 80),(R Z6961 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3455,Z7823,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5176 u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u7 Z1986 7),Z6216,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7155,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3729⟩⟩,⟨⟨⟨Z160,(R (R Z4144 u84 84) u100 100),Z160,Z160⟩,⟨Z1121,(R (R (R Z5517 u32 32) u93 93) u96 96),Z1121,Z1121⟩,⟨Z2230,Z6700,Z2230,Z2230⟩,⟨(R u57 Z2939 57),(R Z7586 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4595,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R (R Z5638 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6857,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7744 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z609,Z5033,Z609,Z609⟩,⟨Z1787,Z5821,Z1787,Z1787⟩,⟨(R u121 Z2547 121),(R Z6996 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7847,Z3524,Z3524⟩⟩,⟨⟨Z859,(R (R Z5241 u32 32) u96 96),Z859,Z859⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2764,(R Z7249 u28 28),Z2764,Z2764⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z5288,Z943,Z943⟩,⟨(R u57 Z2095 57),Z6472,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2848,Z7339,Z2848,Z2848⟩⟩,⟨⟨Z294,(R (R (R Z4371 u32 32) u93 93) u96 96),Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5567 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6747,Z2256,Z2256⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7628 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4919 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1509 62),(R Z5674 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,Z6884,Z2423,Z2423⟩,⟨Z3352,(R Z7769 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z677,(R (R Z5111 u84 84) u93 93),Z677,Z677⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,⟨Z2630,(R Z7036 u52 52),Z2630,Z2630⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5438 u32 32) u96 96),Z1032,Z1032⟩,⟨Z2159,Z6532,Z2159,Z2159⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7390 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4439 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2295,Z6801,Z2295,Z2295⟩,⟨(R u121 Z3059 121),(R Z7694 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4981 u32 32) u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1678 1),(R Z5698 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6908 u31 31),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3422,Z7800,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5152 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u38 Z1926 38),(R Z6065 u31 31),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2660,(R Z7132 u28 28),Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨Z2196,Z6632,Z2196,Z2196⟩,⟨Z2922,(R Z7531 u31 31),Z2922,Z2922⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5623 u32 32) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩,⟨(R u62 Z3193 62),Z7727,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z582 76),Z5012,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u38 Z1729 38),Z5789,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u80 Z2500 80),(R Z6972 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3491,(R Z7828 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R Z5185 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z6248,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2732,(R Z7165 u52 52),Z2732,Z2732⟩,Z3738⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4170 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1127 u94 94),(R (R Z5523 u93 93) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2235,Z6720,Z2235,Z2235⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4614,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R Z5643 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6861 u52 52),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u126 Z3304 126),(R Z7750 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z625,Z5045,Z625,Z625⟩,⟨Z1791,Z5832,Z1791,Z1791⟩,⟨Z2560,(R Z7001 u31 31),Z2560,Z2560⟩,Z3534⟩,⟨⟨Z887,(R (R Z5245 u32 32) u96 96),Z887,Z887⟩,⟨(R u38 Z2041 38),Z6404,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2770,(R Z7254 u28 28),Z2770,Z2770⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z907 90),(R Z5254 u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2064,Z6420,Z2064,Z2064⟩,⟨(R u126 Z2809 126),Z7268,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5528 u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,Z6726,Z2240,Z2240⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5650 u32 32) u96 96),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2390 126),(R Z6867 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3320,(R Z7755 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z647,(R Z5065 u84 84),Z647,Z647⟩,⟨(R Z1815 u100 100),Z5850,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2589,(R Z7006 u31 31),Z2589,Z2589⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z5308,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),Z6492,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2858,(R Z7356 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R Z4408 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,(R Z5578 u93 93),Z1183,Z1183⟩,⟨Z2269,Z6757,Z2269,Z2269⟩,⟨(R u57 Z3022 57),(R Z7644 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4953 u32 32) u96 96),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5682 u100 100),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2448 u127 127),Z6890,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3373,(R Z7779 u31 31),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z689 80),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1897,Z6008,Z1897,Z1897⟩,⟨Z2642,Z7090,Z2642,Z2642⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,(R Z5447 u100 100),Z1056,Z1056⟩,⟨Z2173,(R (R Z6564 u28 28) u52 52),Z2173,Z2173⟩,⟨Z2908,(R Z7503 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4447 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5611 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2318 u61 61),Z6813,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7704 u31 31),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z4986 u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1698 65),(R Z5705 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R Z6923 u31 31),Z2485,Z2485⟩,⟨Z3430,(R Z7810 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z5163 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6100,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2665,Z7145,Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u54 54),(R (R (R (R Z5509 u32 32) u93 93) u96 96) u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2213,Z6660,Z2213,Z2213⟩,⟨Z2927,Z7557,Z2927,Z2927⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4554,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5629 u32 32) u96 96),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2347,(R Z6847 u28 28),Z2347,Z2347⟩,⟨(R u126 Z3201 126),(R (R Z7737 u28 28) u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z588 76),Z5017,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5798,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u57 Z2515 57),(R Z6983 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3503,(R Z7838 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5223 u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2010 71),Z6268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7179 u31 31),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3818,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z5270,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6436,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2826,Z7283,Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4208 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5549 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,(R Z6738 u28 28),Z2244,Z2244⟩,⟨(R u121 Z2960 121),Z7613,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4663,Z436,Z436⟩,⟨Z1455,(R Z5666 u100 100),Z1455,Z1455⟩,⟨Z2402,Z6875,Z2402,Z2402⟩,⟨Z3324,(R Z7760 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨Z2602,Z7017,Z2602,Z2602⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R Z5429 u93 93),Z971,Z971⟩,⟨(R u121 Z2128 121),Z6504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2873 u127 127),(R Z7364 u31 31),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u32 32),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2275 76),Z6761,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z3032 57),Z7681,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨Z1659,(R Z5688 u100 100),Z1659,Z1659⟩,⟨(R Z2452 u127 127),Z6894,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3384,(R (R Z7789 u31 31) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1918 u102 102),Z6029,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2646,Z7102,Z2646,Z2646⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u93 93),Z5468,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2183 u122 122),(R Z6580 u31 31),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2912,Z7515,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4456 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),(R (R Z5615 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2323,Z6831,Z2323,Z2323⟩,⟨(R Z3118 u122 122),Z7713,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4992 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),Z5759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2490 80),Z6931,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3446,Z7818,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z788 80),(R Z5169 u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,⟨Z2703,(R Z7150 u52 52),Z2703,Z2703⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1114,Z1114⟩,⟨Z2223,Z6680,Z2223,Z2223⟩,⟨(R u57 Z2933 57),Z7581,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4590,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,(R (R Z5634 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6852 u31 31),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u63 Z3228 63),(R Z7741 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z592 76),Z5026,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5817,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u121 Z2541 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7844 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5238 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2018 71),(R Z6288 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2757,(R Z7238 u28 28),Z2757,Z2757⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z5282,Z938,Z938⟩,⟨Z2083,(R Z6456 u28 28),Z2083,Z2083⟩,⟨(R u63 Z2834 63),(R Z7333 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z268,Z4342,Z268,Z268⟩,⟨(R u71 Z1167 71),(R Z5562 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,Z6744,Z2250,Z2250⟩,⟨(R (R u121 Z2964 121) u122 122),Z7619,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z4908 u32 32) u84 84) u96 96),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5670 u100 100),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u63 Z2411 63),(R Z6879 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3337,(R (R Z7766 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨Z669,(R (R Z5107 u84 84) u93 93),Z669,Z669⟩,⟨Z1827,Z5964,Z1827,Z1827⟩,⟨(R Z2611 u122 122),Z7030,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5435 u32 32) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2149,Z6516,Z2149,Z2149⟩,⟨(R Z2877 u127 127),Z7372,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4434 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u76 Z2284 76),Z6775,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u121 Z3047 121),(R Z7690 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4972 u93 93),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5694 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3390,(R (R Z7794 u31 31) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5136 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1922 u102 102),Z6056,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2655,Z7121,Z2655,Z2655⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,Z5475,Z1078,Z1078⟩,⟨(R Z2188 u122 122),(R Z6592 u31 31),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2917,(R Z7524 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u7 Z338 7),(R Z4476 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5620 u32 32) u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2332,(R Z6837 u52 52),Z2332,Z2332⟩,⟨(R Z3123 u122 122),Z7719,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4996 u100 100),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u38 Z1723 38),Z5772,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2497,(R Z6962 u31 31),Z2497,Z2497⟩,⟨Z3458,Z7824,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z5181 u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u7 Z1987 7),Z6224,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7156 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3733⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4154 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1123 u94 94),(R (R (R Z5518 u32 32) u93 93) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2232,(R Z6704 u52 52),Z2232,Z2232⟩,⟨(R u57 Z2940 57),(R (R Z7588 u28 28) u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4602,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R Z5639 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u62 Z2364 62),Z6858,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7746 u28 28) u52 52),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨Z1788,Z5828,Z1788,Z1788⟩,⟨(R u121 Z2548 121),(R Z6997 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,(R Z7849 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z864,(R (R Z5242 u32 32) u96 96),Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2766,(R Z7250 u28 28),Z2766,Z2766⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z954,Z5290,Z954,Z954⟩,⟨(R u121 Z2112 121),Z6476,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2852,Z7340,Z2852,Z2852⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4372 u32 32) u93 93) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),(R Z5568 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6748,Z2259,Z2259⟩,⟨Z3018,(R Z7633 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4924 u32 32) u96 96),Z473,Z473⟩,⟨(R u62 Z1510 62),(R Z5676 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2428,Z6885,Z2428,Z2428⟩,⟨Z3353,(R Z7771 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5112 u84 84) u93 93),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R (R Z5439 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2161,(R (R Z6533 u28 28) u31 31),Z2161,Z2161⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7491 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4440 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R (R Z5596 u32 32) u96 96) u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2299,(R Z6804 u52 52),Z2299,Z2299⟩,⟨(R u121 Z3060 121),(R (R Z7695 u28 28) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R Z4982 u32 32) u96 96),Z519,Z519⟩,⟨(R u65 Z1689 65),(R Z5699 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6910,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3424,(R Z7801 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5155 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u38 Z1928 38),(R Z6068 u31 31),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2661,(R Z7133 u28 28),Z2661,Z2661⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1090,Z5485,Z1090,Z1090⟩,⟨Z2198,Z6636,Z2198,Z2198⟩,⟨Z2923,(R Z7535 u31 31),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z361 71),(R Z4492 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5625 u32 32) u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2342,(R Z6843 u28 28),Z2342,Z2342⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z7728 u52 52),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5013,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1732,Z5790,Z1732,Z1732⟩,⟨Z2501,(R Z6973 u31 31),Z2501,Z2501⟩,⟨Z3495,(R Z7830 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z817 1),(R Z5187 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),Z6252,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z7167,Z2735,Z2735⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4171 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1128 u94 94),(R (R Z5524 u93 93) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2236,(R Z6721 u28 28),Z2236,Z2236⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R Z5644 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u126 Z2377 126),Z6863,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7751 u28 28),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z629,Z5049,Z629,Z629⟩,⟨Z1805,Z5833,Z1805,Z1805⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7002 u31 31),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3545⟩,⟨⟨(R Z889 u26 26),(R Z5248 u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z2042 38),Z6408,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2771,(R (R Z7255 u28 28) u52 52),Z2771,Z2771⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z908 90),(R Z5256 u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2076,Z6424,Z2076,Z2076⟩,⟨(R u126 Z2813 126),Z7273,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z6727,Z2241,Z2241⟩,⟨(R u121 Z2957 121),(R Z7601 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R Z5663 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2393 126),Z6869,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3321,(R Z7756 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u93 93),(R Z5068 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1816 u100 100),Z5855,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2590,(R Z7008 u31 31),Z2590,Z2590⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5418 u32 32) u93 93) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),(R Z6496 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,(R Z7357 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),(R Z4416 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R Z5579 u93 93),Z1195,Z1195⟩,⟨Z2271,Z6758,Z2271,Z2271⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7649 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4956,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5683 u100 100),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2449,(R Z6891 u28 28),Z2449,Z2449⟩,⟨Z3375,(R (R Z7780 u31 31) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1908,Z6012,Z1908,Z1908⟩,⟨Z2643,(R Z7097 u28 28),Z2643,Z2643⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u93 93),(R Z5448 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2175,(R Z6568 u28 28),Z2175,Z2175⟩,⟨Z2909,Z7508,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4450 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5612 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2319 u61 61),Z6814,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7705,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z535,(R (R Z4987 u32 32) u96 96),Z535,Z535⟩,⟨(R u65 Z1700 65),Z5754,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2487 80),Z6925,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3441,Z7812,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),(R Z5165 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6124,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2693,Z7147,Z2693,Z2693⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4094,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R (R Z5511 u32 32) u93 93) u96 96),Z1103,Z1103⟩,⟨Z2217,Z6664,Z2217,Z2217⟩,⟨Z2928,Z7561,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z366 71),Z4558,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1367 u31 31),(R (R Z5630 u32 32) u96 96),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2348,(R Z6848 u31 31),Z2348,Z2348⟩,⟨(R u126 Z3202 126),(R (R Z7738 u28 28) u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5018,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5800,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u57 Z2518 57),Z6984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7839,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),(R Z5233 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2012 71),Z6272,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),Z7208,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3820,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5273,Z917,Z917⟩,⟨(R Z2080 u102 102),Z6440,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u63 Z2827 63),(R Z7288 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4319 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5557 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z6740,Z2245,Z2245⟩,⟨(R u121 Z2961 121),Z7614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨Z1464,(R Z5667 u100 100),Z1464,Z1464⟩,⟨(R u63 Z2404 63),(R Z6876 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3326,(R (R Z7761 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z657,(R Z5100 u84 84),Z657,Z657⟩,⟨Z1822,Z5869,Z1822,Z1822⟩,⟨(R Z2607 u122 122),Z7018,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R (R Z5431 u32 32) u96 96) u100 100),Z973,Z973⟩,⟨Z2131,Z6508,Z2131,Z2131⟩,⟨Z2874,(R Z7365 u31 31),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4424 u32 32) u96 96) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1212,Z1212⟩,⟨(R u76 Z2278 76),(R Z6762 u52 52),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z3033 57),(R Z7685 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z485 90),Z4964,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u1 Z1663 1),(R Z5689 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2453 u127 127),Z6895,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3385,(R Z7790 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z705,(R (R (R Z5125 u32 32) u84 84) u96 96),Z705,Z705⟩,⟨(R Z1919 u102 102),Z6032,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,(R Z7118 u28 28),Z2647,Z2647⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u93 93),Z5471,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2185 u122 122),(R Z6584 u31 31),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2913,Z7518,Z2913,Z2913⟩⟩,⟨⟨Z334,(R (R Z4459 u32 32) u96 96),Z334,Z334⟩,⟨(R u90 Z1317 90),(R (R Z5617 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2325,Z6832,Z2325,Z2325⟩,⟨(R Z3119 u122 122),Z7714,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4993 u100 100),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1712,Z5761,Z1712,Z1712⟩,⟨Z2491,(R Z6950 u31 31),Z2491,Z2491⟩,⟨Z3451,Z7819,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5170 u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u7 Z1981 7),Z6192,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2714 u84 84),Z7153,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1115,Z1115⟩,⟨Z2224,(R Z6684 u52 52),Z2224,Z2224⟩,⟨(R u57 Z2935 57),Z7583,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4591,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R (R Z5635 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u62 Z2358 62),(R (R Z6854 u31 31) u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7742 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1765,Z5819,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,Z7845,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5239 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2019 71),Z6292,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2758,Z7241,Z2758,Z2758⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,Z5285,Z940,Z940⟩,⟨(R u57 Z2086 57),(R Z6460 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z2836 63),(R Z7334 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z5563 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6745,Z2253,Z2253⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7623,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4913 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1472 u61 61),(R Z5672 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2413 63),Z6880,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3339,(R Z7767 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z670,(R (R Z5108 u84 84) u93 93),Z670,Z670⟩,⟨Z1829,Z5976,Z1829,Z1829⟩,⟨(R Z2612 u122 122),(R Z7032 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5436 u32 32) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2151,Z6524,Z2151,Z2151⟩,⟨Z2878,Z7383,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4435 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R (R Z5593 u32 32) u96 96) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2287 76),(R Z6796 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u121 Z3048 121),(R Z7692 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4977 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5695 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2475 u64 64),(R Z6899 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3412,Z7798,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5148 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1923,Z6057,Z1923,Z1923⟩,⟨Z2658,(R (R Z7128 u28 28) u31 31),Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5479,Z1079,Z1079⟩,⟨Z2189,(R (R Z6596 u31 31) u52 52),Z2189,Z2189⟩,⟨Z2920,(R Z7526 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z340 7),(R Z4478 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5621 u32 32) u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2334,(R (R Z6839 u28 28) u31 31),Z2334,Z2334⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7723,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4997 u100 100),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u38 Z1724 38),Z5777,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u80 Z2498 80),Z6965,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3488,(R Z7825 u52 52),Z3488,Z3488⟩⟩,⟨⟨(R (R u80 Z808 80) u96 96),(R Z5183 u84 84),(R (R u80 Z808 80) u96 96),(R (R u80 Z808 80) u96 96)⟩,⟨(R u7 Z1990 7),(R Z6228 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7163,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3735⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4158 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u94 94),(R (R (R Z5519 u32 32) u93 93) u96 96),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2233,Z6708,Z2233,Z2233⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5640 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6859,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R u126 Z3301 126),(R Z7747 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z620,Z5036,Z620,Z620⟩,⟨Z1789,Z5829,Z1789,Z1789⟩,⟨(R u121 Z2550 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3528,Z7850,Z3528,Z3528⟩⟩,⟨⟨Z877,(R (R Z5243 u32 32) u96 96),Z877,Z877⟩,⟨Z2024,(R Z6368 u31 31),Z2024,Z2024⟩,⟨Z2767,(R Z7252 u28 28),Z2767,Z2767⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨(R u121 Z2115 121),Z6480,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2854,(R Z7341 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R Z296 u102 102),(R Z4384 u93 93),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),(R Z5570 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2264 u12 12),Z6751,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7634 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4925 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),(R Z5678 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2429,Z6887,Z2429,Z2429⟩,⟨Z3355,(R Z7772 u31 31),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5113 u84 84) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1839 u52 52),(R Z5992 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2634 u52 52),Z7045,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R (R Z5441 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2162,(R (R Z6536 u28 28) u31 31),Z2162,Z2162⟩,⟨(R (R Z2902 u54 54) u64 64),Z7494,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4442 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R (R Z5608 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2304,(R Z6808 u28 28),Z2304,Z2304⟩,⟨(R Z3069 u127 127),(R Z7696 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4983 u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1692 65),(R Z5700 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6919,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3425,Z7803,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R Z5157 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1931 38),Z6080,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2662,(R (R Z7135 u28 28) u52 52),Z2662,Z2662⟩,Z3692⟩⟩,⟨⟨⟨Z88,(R Z4068 u93 93),Z88,Z88⟩,⟨(R Z1098 u54 54),Z5486,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2207,Z6644,Z2207,Z2207⟩,⟨Z2924,Z7542,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4498 u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R (R Z5626 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2344,(R Z6844 u28 28),Z2344,Z2344⟩,⟨(R u126 Z3195 126),(R (R Z7733 u28 28) u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5014,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1736,Z5792,Z1736,Z1736⟩,⟨Z2507,Z6976,Z2507,Z2507⟩,⟨Z3498,Z7834,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z823 1),(R Z5188 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1996 7),(R Z6256 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7168 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3741⟩⟩,⟨⟨⟨Z194,(R Z4172 u84 84),Z194,Z194⟩,⟨Z1129,(R (R Z5525 u93 93) u100 100),Z1129,Z1129⟩,⟨Z2237,Z6723,Z2237,Z2237⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7593 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R Z5645 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u126 Z2380 126),Z6864,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3317,(R (R Z7752 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z632,(R (R Z5059 u84 84) u93 93),Z632,Z632⟩,⟨Z1808,Z5835,Z1808,Z1808⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7003 u31 31),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3547⟩,⟨⟨(R u90 Z895 90),(R Z5250 u100 100),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z2044 38),(R Z6409 u28 28),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u126 Z2800 126),(R Z7258 u31 31),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z5268,Z909,Z909⟩,⟨(R (R Z2077 u100 100) u102 102),Z6428,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u126 Z2816 126),Z7274,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4204 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z6731,Z2242,Z2242⟩,⟨(R u121 Z2958 121),Z7607,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1430 76),(R Z5664 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),Z6870,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3322,(R (R Z7757 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R Z650 u93 93),(R Z5069 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1817,Z5863,Z1817,Z1817⟩,⟨Z2596,Z7012,Z2596,Z2596⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5419 u93 93) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),(R Z6497 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2864,(R Z7359 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4421 u32 32) u96 96) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1205,(R Z5581 u93 93),Z1205,Z1205⟩,⟨(R u76 Z2272 76),Z6759,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7651 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4958,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5684 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2450 u127 127),(R Z6892 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3376,(R Z7783 u31 31),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1911,Z6016,Z1911,Z1911⟩,⟨Z2644,Z7099,Z2644,Z2644⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R Z5452 u100 100),Z1072,Z1072⟩,⟨Z2177,(R Z6572 u31 31),Z2177,Z2177⟩,⟨Z2910,(R Z7512 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4451 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5613 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2320 u61 61),(R Z6816 u52 52),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7707,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4988 u32 32) u96 96),Z545,Z545⟩,⟨(R u65 Z1701 65),Z5755,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,Z6926,Z2488,Z2488⟩,⟨Z3443,(R Z7813 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R Z5167 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6136 u31 31),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2694,Z7148,Z2694,Z2694⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4116,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1105,Z1105⟩,⟨Z2220,(R Z6668 u52 52),Z2220,Z2220⟩,⟨Z2929,(R Z7568 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u71 Z367 71),Z4562,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R (R Z5632 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u62 Z2351 62),(R Z6849 u31 31),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3207 126),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5019,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5809,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,(R Z7840 u52 52),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z6276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2748,(R Z7217 u28 28),Z2748,Z2748⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3821,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,Z5274,Z922,Z922⟩,⟨(R Z2081 u100 100),Z6448,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2830 63),(R Z7322 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,(R Z4321 u100 100),Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5559 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6741,Z2247,Z2247⟩,⟨(R u121 Z2962 121),Z7615,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4683,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5668 u100 100),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u63 Z2407 63),Z6877,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3328,(R Z7763 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z658,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),Z658,Z658⟩,⟨Z1823,(R Z5918 u31 31),Z1823,Z1823⟩,⟨(R Z2608 u122 122),Z7026,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,(R (R Z5433 u32 32) u96 96),Z976,Z976⟩,⟨Z2136,Z6512,Z2136,Z2136⟩,⟨(R Z2875 u127 127),(R Z7366 u31 31),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4431 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1224,Z1224⟩,⟨Z2280,Z6772,Z2280,Z2280⟩,⟨(R u57 Z3034 57),(R (R Z7688 u28 28) u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1666 1),(R Z5691 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3386,(R Z7791 u31 31),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5133 u84 84) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u102 102),Z6040,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2648,(R Z7119 u31 31),Z2648,Z2648⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,Z5473,Z1076,Z1076⟩,⟨(R Z2186 u122 122),(R Z6585 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2914,(R Z7520 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4463 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),(R (R Z5618 u32 32) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2326,Z6834,Z2326,Z2326⟩,⟨(R Z3120 u122 122),Z7715,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4994 u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1715,Z5766,Z1715,Z1715⟩,⟨(R u80 Z2493 80),Z6955,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3454,(R Z7821 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5173 u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u7 Z1984 7),(R Z6200 u31 31),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7154,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3725⟩⟩,⟨⟨⟨Z141,(R (R Z4142 u84 84) u100 100),Z141,Z141⟩,⟨Z1118,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1118,Z1118⟩,⟨Z2226,Z6688,Z2226,Z2226⟩,⟨(R u57 Z2937 57),Z7584,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z387,Z4594,Z387,Z387⟩,⟨Z1374,(R (R Z5636 u32 32) u96 96),Z1374,Z1374⟩,⟨(R u62 Z2360 62),Z6856,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7743 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1773,Z5820,Z1773,Z1773⟩,⟨(R u121 Z2544 121),(R Z6995 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z7846 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5240 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),Z6352,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2761,(R (R Z7248 u28 28) u31 31),Z2761,Z2761⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5287,Z942,Z942⟩,⟨(R u57 Z2089 57),Z6468,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z2839 63),Z7338,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z290,Z4364,Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5564 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6746 u52 52),Z2254,Z2254⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7627,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4918 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5673 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u63 Z2417 63),(R Z6881 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3351,(R (R Z7768 u28 28) u52 52),Z3351,Z3351⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z5110 u84 84) u93 93),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1831,Z5980,Z1831,Z1831⟩,⟨Z2613,Z7033,Z2613,Z2613⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1023,(R (R Z5437 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2157,(R Z6528 u52 52),Z2157,Z2157⟩,⟨Z2888,Z7388,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4436 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u96 96),(R (R (R Z5594 u32 32) u96 96) u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2289 u100 100),Z6799,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z3058 121),(R Z7693 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4979 u32 32) u96 96) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1677 1),(R Z5696 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6900,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3413,Z7799,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5150 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u38 Z1925 38),Z6060,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2659,(R Z7130 u28 28),Z2659,Z2659⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5481,Z1082,Z1082⟩,⟨Z2194,(R Z6600 u31 31),Z2194,Z2194⟩,⟨Z2921,(R (R Z7529 u28 28) u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u7 Z341 7),(R Z4482 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5622 u32 32) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2336,(R Z6840 u28 28),Z2336,Z2336⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7725 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5000 u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,Z5781,Z1726,Z1726⟩,⟨(R u80 Z2499 80),Z6967,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3489,Z7827,Z3489,Z3489⟩⟩,⟨⟨Z811,(R Z5184 u84 84),Z811,Z811⟩,⟨(R u7 Z1992 7),Z6244,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z7164,Z2719,Z2719⟩,Z3737⟩⟩,⟨⟨⟨Z164,(R Z4162 u84 84),Z164,Z164⟩,⟨(R Z1126 u94 94),(R (R Z5522 u93 93) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2234,Z6713,Z2234,Z2234⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4611,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1385,(R (R Z5641 u32 32) u96 96),Z1385,Z1385⟩,⟨(R u62 Z2367 62),Z6860,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3302 126),(R Z7749 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z621,Z5040,Z621,Z621⟩,⟨Z1790,Z5830,Z1790,Z1790⟩,⟨(R u121 Z2551 121),(R Z7000 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3531,(R Z7852 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5244 u32 32) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2030,Z6400,Z2030,Z2030⟩,⟨Z2769,(R Z7253 u28 28),Z2769,Z2769⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,Z5305,Z961,Z961⟩,⟨(R u121 Z2117 121),Z6484,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2855,Z7342,Z2855,Z2855⟩⟩,⟨⟨(R Z297 u102 102),(R Z4392 u93 93),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1177,(R Z5575 u93 93),Z1177,Z1177⟩,⟨(R Z2266 u12 12),(R Z6754 u28 28),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u57 Z3020 57),Z7639,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4929,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5680 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2438,Z6888,Z2438,Z2438⟩,⟨Z3357,(R Z7777 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1871,(R Z5996 u31 31),Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z7063,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z5444 u100 100),Z1049,Z1049⟩,⟨Z2164,(R Z6548 u28 28),Z2164,Z2164⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7497,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4443 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5609 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6810,Z2310,Z2310⟩,⟨Z3071,(R Z7697 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4984 u32 32) u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1694 65),(R Z5702 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z6920,Z2482,Z2482⟩,⟨Z3427,Z7804,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z5158 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u38 Z1937 38),Z6084,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2663,(R Z7137 u31 31),Z2663,Z2663⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4071 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1099 u54 54),Z5492,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2209,Z6652,Z2209,Z2209⟩,⟨Z2925,Z7547,Z2925,Z2925⟩⟩,⟨⟨(R u71 Z363 71),(R Z4500 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1355,(R (R Z5627 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2345,(R Z6845 u28 28),Z2345,Z2345⟩,⟨(R u126 Z3197 126),(R (R Z7734 u28 28) u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5015,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1746,Z5793,Z1746,Z1746⟩,⟨(R u57 Z2509 57),Z6978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3500,(R Z7835 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5209 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),(R Z6260 u31 31),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7170 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4174 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2238,Z6724,Z2238,Z2238⟩,⟨(R u121 Z2954 121),(R Z7594 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4632,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R Z5647 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z6865,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z638,(R (R (R Z5060 u32 32) u84 84) u96 96),Z638,Z638⟩,⟨(R Z1813 u100 100),Z5845,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2585 u54 54),(R Z7004 u31 31),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3550⟩,⟨⟨Z897,(R Z5251 u100 100),Z897,Z897⟩,⟨Z2047,(R Z6412 u28 28),Z2047,Z2047⟩,⟨(R u126 Z2803 126),(R Z7261 u31 31),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34203 ok34203)
