import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035922481624170540) (lf 57349) (lf 57349)) (node (lf 1297071879269613584) (lf 7822320306140008218676) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 5570601027) (lf 630578721601978376) (lf 5570601027) (lf 5570601027)) (lf 57181383442500)) (node (node (lf 13490004101) (lf 954875280517398604) (lf 13490004101) (lf 13490004101)) (node (lf 8486322024707295297670) (lf 8412670160794827784246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 5534689831825006821388) (lf 48933166964805) (lf 48933166964805)) (lf 131957436039342)) (node (node (lf 10805715085) (lf 1080990363735162982) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 954873079279550536) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 81370840432660) (lf 6375989319) (lf 6375989319)) (lf 3252619)) (node (node (lf 14563844233) (lf 1080949679992946716) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 1117015867118256212) (lf 135802505322647) (lf 135802505322647)) (node (lf 136903762026697) (lf 972874283515314224) (lf 136903762026697) (lf 136903762026697)) (lf 3277107))) (node (node (node (lf 1335429) (lf 1080962874132037639) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 8486457135990288580660) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 675614717875765256) (lf 55530505183301) (lf 55530505183301)) (lf 4353927054535982596134)) (node (node (lf 80999653353768227677749252) (lf 1080980466318344199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 1080987068085960758) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933703852041) (lf 8781316788803793485836) (lf 48933703852041) (lf 48933703852041)) (lf 974931)) (node (node (lf 10403111059) (lf 1008905283046899740) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833297) (lf 123158724952136) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226405969936) (lf 7453205266386399789082) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3326221)) (node (node (lf 10537361555) (lf 7822320301741961707564) (lf 10537361555) (lf 10537361555)) (node (lf 12953526453) (lf 131956428636246) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 972886383511928902) (lf 122610245066907) (lf 122610245066907)) (lf 3260747))) (node (node (node (lf 4630585349) (lf 1026920779927552054) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 1080987067951743028) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 7453232278088559411208) (lf 125907571875973) (lf 125907571875973)) (lf 66528037642343)) (node (node (lf 647179) (lf 136347495612427) (lf 647179) (lf 647179)) (node (lf 26391299309580) (lf 8412634137495366893632) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829040083011) (lf 909828289194442764) (lf 58829040083011) (lf 58829040083011)) (lf 8121147447)) (node (node (lf 117110136283283) (lf 7822320292945868685340) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388643) (lf 8486457149184428113996) (lf 12282388643) (lf 12282388643)) (node (lf 48384216547396) (lf 828753601907441700) (lf 48384216547396) (lf 48384216547396)) (lf 3277079)) (node (node (lf 86322065875085) (lf 123156845740076) (lf 86322065875085) (lf 86322065875085)) (node (lf 11946770586) (lf 1035947768177016922) (lf 11946770586) (lf 11946770586)) (node (lf 52232909938767) (lf 8191246185913173721150) (lf 52232909938767) (lf 52232909938767)) (lf 3277151))) (node (node (node (lf 1105927) (lf 954873081225707592) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 7527172402059630149686) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687948871) (lf 882780299124572168) (lf 56630687948871) (lf 56630687948871)) (lf 62129856929895)) (node (node (lf 1433759) (lf 125359359058020) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1035951072483262528) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 6272613642368306118676) (lf 44535388872717) (lf 44535388872717)) (lf 8121024600)) (node (node (lf 84023517546408279781031942) (lf 1026906483659030556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 9150621000632472748108) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 882796791798988838) (lf 65426780905495) (lf 65426780905495)) (lf 3162407)) (node (node (lf 10805829783) (lf 819754093999734836) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1117018059967381604) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 111057654382666) (lf 1859683) (lf 1859683)) (lf 819740897712504843)))) (node (node (node (node (lf 548869) (lf 1116987274916986924) (lf 548869) (lf 548869)) (node (lf 15100813469) (lf 8486403092794760036404) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 5903624711100845686792) (lf 14161584323) (lf 14161584323)) (lf 125909316706469)) (node (node (lf 1646729) (lf 1117004867103031372) (lf 1646729) (lf 1646729)) (node (lf 12416589991) (lf 9150539923744552026166) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874311) (lf 6124985642184786214924) (lf 57729796874311) (lf 57729796874311)) (lf 62129856913489)) (node (node (lf 11879587985) (lf 136347495776267) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 123158724788296) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 972878684648833046) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 14564139169) (lf 7084360466799689891884) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 1035944469642133588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 104465953325118) (lf 15101272265) (lf 15101272265)) (lf 3227973))) (node (node (node (lf 1597575) (lf 1116991671687872523) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 123157382610996) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150469) (lf 7231817306008113594376) (lf 55530505150469) (lf 55530505150469)) (lf 135805726941383)) (node (node (lf 95118293049477) (lf 1117009263874179083) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 8855473083357955145782) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 7305604284502109274124) (lf 110514274869385) (lf 110514274869385)) (lf 679987)) (node (node (lf 14161240211) (lf 7527091322972686172188) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607889) (lf 1026930673317609544) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 891797395594592282) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 8855337969871575646252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 1117018059967332438) (lf 16711622837) (lf 16711622837)) (node (lf 1843419) (lf 111063023091786) (lf 1843419) (lf 1843419)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 1116992772475125814) (lf 2483200005) (lf 2483200005)) (node (lf 12148056227) (lf 8855464075059188760628) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 8781397851398063046664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129454227529)) (node (node (lf 81605370723245044590002182) (lf 1026940568519524363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 8412670166292385923136) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385855918090) (lf 891789697402585100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798679)) (node (node (lf 12147925125) (lf 8486403079600620503068) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 1026932871938097228) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 90166933454884) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 1302559) (lf 1008926174841880620) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 1035953273654001764) (lf 4362592311) (lf 4362592311)) (node (lf 123710025195679) (lf 891820485338775620) (lf 123710025195679) (lf 123710025195679)) (lf 3211625))) (node (node (node (lf 581639) (lf 123158724673543) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 1008916279908171830) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821735768159698950) (lf 7453376393276635529224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856897071)) (node (node (lf 1187857) (lf 15033253899) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 9150620994035402981440) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 7453205263087864905748) (lf 112713566560397) (lf 112713566560397)) (lf 136905708208312)) (node (node (lf 819742003734659206) (lf 1116978477548617756) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 531454995955236886) (lf 123159530094676) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 4353854987594686316566) (lf 91266445082662) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3309863)) (node (node (lf 12819095707) (lf 8486322028001467220020) (lf 12819095707) (lf 12819095707)) (node (lf 4362469408) (lf 1117024657037197418) (lf 4362469408) (lf 4362469408)) (node (lf 7181492323) (lf 1071975465952804952) (lf 7181492323) (lf 7181492323)) (lf 123155771523083)))) (node (node (node (node (lf 548875) (lf 900818890849321012) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 7822338320538517733428) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 5682272789415183171592) (lf 15235342531) (lf 15235342531)) (lf 125909249589412)) (node (node (lf 614411) (lf 123159530496084) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 1080963973643943990) (lf 11879620745) (lf 11879620745)) (node (lf 57729259986953) (lf 7010429357724455305228) (lf 57729259986953) (lf 57729259986953)) (lf 62129789796432)) (node (node (lf 1812111379) (lf 1117024658312331376) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1080973869248593992) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040845519) (lf 7969849206241004863510) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 972878685320429716) (lf 7379517379178834346028) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12416639157) (lf 1117009263874359380) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 891820490707484740) (lf 1794139) (lf 1794139)) (lf 3211591))) (node (node (node (lf 1335443) (lf 900819985864507403) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1080962874132316212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342723) (lf 720650714149552136) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365720846534)) (node (node (lf 7527046280383705464964) (lf 15033524310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 900825484362317888) (lf 11745452195) (lf 11745452195)) (node (lf 110514207752328) (lf 7231844329804901122060) (lf 110514207752328) (lf 110514207752328)) (lf 2023603)) (node (node (lf 46732801122323) (lf 8412535038512355262492) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187619) (lf 8855473093253559795784) (lf 3557187619) (lf 3557187619)) (node (lf 14295916739) (lf 891813892027105312) (lf 14295916739) (lf 14295916739)) (lf 3195157)) (node (node (lf 15944730714125) (lf 1008918478260371500) (lf 15944730714125) (lf 15944730714125)) (node (lf 2039993) (lf 136347495776342) (lf 2039993) (lf 2039993)) (node (lf 1843413) (lf 12348883024) (lf 1843413) (lf 1843413)) (lf 3178841))) (node (node (node (lf 10000343173) (lf 918839886428602432) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 9150620987438333214772) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 891813890416492552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 61030076801099)) (node (node (lf 1433745) (lf 119853881704459) (lf 1433745) (lf 1433745)) (node (lf 96768634470540) (lf 123158187917376) (lf 96768634470540) (lf 96768634470540)) (node (lf 927853687049044106) (lf 999876089399083020) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130743)) (node (node (lf 117110136348821) (lf 954848888681562140) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557064724) (lf 9150566957436944203852) (lf 3557064724) (lf 3557064724)) (node (lf 48934106587207) (lf 882806693175001126) (lf 48934106587207) (lf 48934106587207)) (lf 3326235)) (node (node (lf 6375612447) (lf 123156845903916) (lf 6375612447) (lf 6375612447)) (node (lf 12953575607) (lf 126458870448230) (lf 12953575607) (lf 12953575607)) (node (lf 1008928926708908190) (lf 107759119499332) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309935))) (node (node (node (lf 1630343) (lf 1026930675532202056) (lf 1630343) (lf 1630343)) (node (lf 10847144912192639614982) (lf 8855337975369133785142) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127007486173379) (lf 891787499989942280) (lf 127007486173379) (lf 127007486173379)) (lf 7449927759)) (node (node (lf 5435957261) (lf 136354475212811) (lf 5435957261) (lf 5435957261)) (node (lf 12819243183) (lf 8486421118188385828936) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 7453277320681902964756) (lf 1695823) (lf 1695823)) (lf 7919747166)) (node (node (lf 10805764233) (lf 1026943870812586012) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091735) (lf 1117009263874195540) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 891813893100847152) (lf 66526426882121) (lf 66526426882121)) (lf 3244331)) (node (node (lf 14966841503) (lf 7379562419573154644020) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 5903588682303826657288) (lf 106115288670369) (lf 106115288670369)) (lf 15369789635) (lf 1080949681804935196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157383045172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8855355988668131672116) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 7453160220494521352200) (lf 1613893) (lf 1613893)) (lf 61029942616103)) (node (node (lf 1663115) (lf 1026937272601968724) (lf 1663115) (lf 1663115)) (node (lf 101166882275492) (lf 9150566945342316298294) (lf 101166882275492) (lf 101166882275492)) (node (lf 57730333745221) (lf 666609716033650700) (lf 57730333745221) (lf 57730333745221)) (lf 16175186096)) (node (node (lf 10134659219) (lf 1008900885000323100) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 8486484168583169130568) (lf 16174686383) (lf 16174686383)) (node (lf 12396576851988690042896) (lf 6272613645666841002010) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3195149)) (node (node (lf 1269787) (lf 7379562415175108132908) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 1117012562409111638) (lf 1515703) (lf 1515703)) (node (lf 50033282596890) (lf 107764488405060) (lf 50033282596890) (lf 50033282596890)) (lf 3342663))) (node (node (node (lf 1089541) (lf 981884783653765174) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 9150566944242804670516) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 6272640657369000624136) (lf 117111747322053) (lf 117111747322053)) (lf 1108016365720617126)) (node (node (lf 139271) (lf 131948912230411) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 900825485704495168) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 738667310071709708) (lf 1663051) (lf 1663051)) (lf 135255098540210)) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482931) (lf 9150666034429723279432) (lf 1482931) (lf 1482931)) (node (lf 1744981) (lf 882793493264105504) (lf 1744981) (lf 1744981)) (lf 3326229)) (node (node (lf 17594132365324) (lf 8412670155297269645356) (lf 17594132365324) (lf 17594132365324)) (node (lf 12013887643) (lf 123159932911706) (lf 12013887643) (lf 12013887643)) (node (lf 1745053) (lf 1071975470918910040) (lf 1745053) (lf 1745053)) (lf 3342681))) (node (node (node (lf 13221601413) (lf 1026926277485690944) (lf 13221601413) (lf 13221601413)) (node (lf 12148056197) (lf 7379562420672666271798) (lf 12148056197) (lf 12148056197)) (node (lf 56629748359235) (lf 101164197412872) (lf 56629748359235) (lf 56629748359235)) (lf 60480320978986)) (node (node (lf 1695883) (lf 1117012562409111559) (lf 1695883) (lf 1695883)) (node (lf 3288719403) (lf 1008926176184057920) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 7231817312605183361044) (lf 1679437) (lf 1679437)) (lf 66528440295513)) (node (node (lf 47832447049751) (lf 8855392004271011168284) (lf 47832447049751) (lf 47832447049751)) (node (lf 828761849185206420) (lf 1117015866581385292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641470487) (lf 972878685722574886) (lf 52232641470487) (lf 52232641470487)) (lf 3277089)) (node (node (lf 4228112407) (lf 9150666019036560490540) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372703) (lf 1117024664016584816) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321377) (lf 108858631127110) (lf 15101321377) (lf 15101321377)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1080973871060746312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 8486421108292781178934) (lf 15503581351) (lf 15503581351)) (node (lf 1035941177416278150) (lf 999873890375827464) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132507192058031)) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 8043735289215570313288) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 882786896194338836) (lf 7449747535) (lf 7449747535)) (lf 3162371)) (node (node (lf 14563860617) (lf 8855464061865049227292) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 1026943874570682452) (lf 105015642841255) (lf 105015642841255)) (node (lf 1549304248486494280) (lf 7305766433879904206896) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 3211569)) (node (node (lf 10625612834976808796176) (lf 8486367063997741006900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115221553312) (lf 6493884492663606050824) (lf 106115221553312) (lf 106115221553312)) (lf 1876069) (lf 810742500255236140))))) (node (node (node (node (node (lf 90117) (lf 1080958477897957420) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 900818887292551220) (lf 12953329823) (lf 12953329823)) (node (lf 5033746499) (lf 8781280757807751200776) (lf 5033746499) (lf 5033746499)) (lf 57181383442468)) (node (node (lf 1187977) (lf 112159514869836) (lf 1187977) (lf 1187977)) (node (lf 11879637157) (lf 8486457137089800208438) (lf 11879637157) (lf 11879637157)) (node (lf 57729259987013) (lf 5682263784414951669772) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317645164718)) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622125) (lf 8855392028460266979400) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 828753600967917590) (lf 7449731143) (lf 7449731143)) (lf 3260675)) (node (node (lf 14564139157) (lf 1116978477548781596) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 8486529211176512684116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 8781623053369664536624) (lf 14564368585) (lf 14564368585)) (lf 3350935))) (node (node (node (lf 1597573) (lf 1080962874132037643) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 954862084163272756) (lf 3422904355) (lf 3422904355)) (node (lf 55531042054213) (lf 5903651732698609958920) (lf 55531042054213) (lf 55531042054213)) (lf 131407143526599)) (node (node (lf 81000833945388945089052676) (lf 1080980466318344203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1117015865104990262) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 6272586616372495335436) (lf 57729796874249) (lf 57729796874249)) (lf 974899)) (node (node (lf 12013723795) (lf 810733701947621404) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 1080987069293920328) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 828753601236353050) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 14698127515) (lf 1008916279237083180) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184565) (lf 136354475212886) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 999907981276201030) (lf 122610245001371) (lf 122610245001371)) (lf 3342667))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 1409392645) (lf 1409392645)) (node (lf 10773132750418740527108) (lf 1117015864970772532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 747672310303211528) (lf 125908377247941) (lf 125908377247941)) (lf 62129454243913)) (node (node (lf 385055) (lf 136348770959446) (lf 385055) (lf 385055)) (node (lf 24741830492172) (lf 9150503900445091135552) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829979623499) (lf 101164465651724) (lf 58829979623499) (lf 58829979623499)) (lf 974951)) (node (node (lf 10537312389) (lf 900805693153017884) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 8855392030659290234956) (lf 12282388627) (lf 12282388627)) (node (lf 48384216547348) (lf 101166076264484) (lf 48384216547348) (lf 48384216547348)) (lf 3293463)) (node (node (lf 10537361557) (lf 1026915279752052780) (lf 10537361557) (lf 10537361557)) (node (lf 104465551409306) (lf 9150621008329054142554) (lf 104465551409306) (lf 104465551409306)) (node (lf 6376087639) (lf 7453376426261984362564) (lf 6376087639) (lf 6376087639)) (lf 3318163))) (node (node (node (lf 73735) (lf 954873081494143048) (lf 73735) (lf 73735)) (node (lf 125906229436549) (lf 7822320307239519846454) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 7969876220142187741192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584211051)) (node (node (lf 1695903) (lf 125359358771211) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1117015865776078912) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099844) (lf 828750302298767380) (lf 43985633099844) (lf 43985633099844)) (lf 16712122584)) (node (node (lf 12282159251) (lf 1035913683047989276) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 1117004865827848268) (lf 34638307581975) (lf 34638307581975)) (node (lf 4353854988144777773126) (lf 891803991053746214) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3211559)) (node (node (lf 12819112095) (lf 8043600170231632674868) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 9150666049822886068324) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 118754235842640) (lf 6913040483) (lf 6913040483)) (lf 900805696709787676)))) (node (node (node (node (lf 155655) (lf 819754091852234759) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 900818888634728500) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 7305577260705321746440) (lf 15235326147) (lf 15235326147)) (lf 15369781444)) (node (node (lf 106507) (lf 116557292945492) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 123157516828726) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453641) (lf 6272559594774731063308) (lf 44535120453641) (lf 44535120453641)) (lf 62129856913457)) (node (node (lf 792721505079361672) (lf 136348770959466) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695672337) (lf 1026930672914841672) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714443) (lf 999900282413105174) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 14564139145) (lf 7379508371979579588652) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 8855473099850629562452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 972881985465417790) (lf 16711950553) (lf 16711950553)) (lf 3260741))) (node (node (node (lf 1204363) (lf 1116991672963498036) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 1026919677798563892) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 7305604282303086018568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135805726941351)) (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 9150620988537844842550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 7453178237092054122508) (lf 119310502125705) (lf 119310502125705)) (lf 64877763379250)) (node (node (lf 7748434236364146507923) (lf 7822239228152575868956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8855464086054305038408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151123) (lf 828753601639006240) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 1286173) (lf 9150485875051465343020) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 1080990361923141718) (lf 1581241) (lf 1581241)) (node (lf 1794261) (lf 111063023288394) (lf 1794261) (lf 1794261)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 900825487650652224) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 9150611980239078457396) (lf 15369281699) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 6494019600652427411464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66527500738633)) (node (node (lf 1187979) (lf 1026940571136852058) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8486457142587358347328) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 891789699013197836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798647)) (node (node (lf 14295408773) (lf 8855337961075482624028) (lf 14295408773) (lf 14295408773)) (node (lf 3557179428) (lf 1080976068271849548) (lf 3557179428) (lf 3557179428)) (node (lf 14564368581) (lf 828755801064947750) (lf 14564368581) (lf 14564368581)) (lf 3244315)) (node (node (lf 2214846491) (lf 9150566939844758159404) (lf 2214846491) (lf 2214846491)) (node (lf 4362592303) (lf 125359358820452) (lf 4362592303) (lf 4362592303)) (node (lf 123160269373646) (lf 909834882237677636) (lf 123160269373646) (lf 123160269373646)) (lf 3309929))) (node (node (node (lf 1122439) (lf 123158725189704) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 8412616117599299239990) (lf 56628540203047) (lf 56628540203047)) (node (lf 113812943986883) (lf 891787498379329544) (lf 113812943986883) (lf 113812943986883)) (lf 7584210991)) (node (node (lf 1140957193) (lf 131956428857456) (lf 1140957193) (lf 1140957193)) (node (lf 7449600047) (lf 9150666030031676768320) (lf 7449600047) (lf 7449600047)) (node (lf 13758980237) (lf 8781370836397368541204) (lf 13758980237) (lf 13758980237)) (lf 16711876792)) (node (node (lf 10805764245) (lf 1008926173768138780) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 1026937269984608340) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 7305703380186586021930) (lf 1777753) (lf 1777753)) (lf 3326247)) (node (node (lf 14966579355) (lf 819754095341912116) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 5460866824533992112136) (lf 106115691389105) (lf 106115691389105)) (lf 7181459523) (lf 1026906483658555403)))) (node (node (node (node (lf 286739) (lf 918833289358835764) (lf 286739) (lf 286739)) (node (lf 15101075617) (lf 918833285802065972) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 6272568599774962565128) (lf 14161633475) (lf 14161633475)) (lf 15369535652)) (node (node (lf 1155211) (lf 123159530078219) (lf 1155211) (lf 1155211)) (node (lf 12416491657) (lf 1116992771199778870) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 7231790286609372577804) (lf 48933703852101) (lf 48933703852101)) (lf 62129789796400)) (node (node (lf 3422724115) (lf 6715389547731715719196) (lf 3422724115) (lf 3422724115)) (node (lf 11216124835161333678096) (lf 1117002666804428872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434573) (lf 891795194960723990) (lf 62127843434573) (lf 62127843434573)) (lf 3293449)) (node (node (lf 972878684649324680) (lf 7822239236948668891180) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526455) (lf 9150666041026793046100) (lf 12953526455) (lf 12953526455)) (node (lf 52232909840411) (lf 107764488208452) (lf 52232909840411) (lf 52232909840411)) (lf 3227975))) (node (node (node (lf 1597587) (lf 918834388870463542) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1116991671688151092) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 6272631650169745866760) (lf 125907571876035) (lf 125907571876035)) (lf 1108016365720846502)) (node (node (lf 7527046286980976582794) (lf 126452897726550) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 783720904639398026) (lf 1008916280579260480) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972888033719779464) (lf 7305631306099873546252) (lf 972888033719779464) (lf 972888033719779464)) (lf 1859795)) (node (node (lf 29139004465157) (lf 8486322014807327686684) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187603) (lf 9150620998433449492552) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 101165807829024) (lf 14295916691) (lf 14295916691)) (lf 3227925)) (node (node (lf 18143888187405) (lf 9150503889449974857772) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819259563) (lf 1117024657037197398) (lf 12819259563) (lf 12819259563)) (node (lf 1843405) (lf 130854232637520) (lf 1843405) (lf 1843405)) (lf 3211609))) (node (node (node (lf 13221568645) (lf 981890281211904064) (lf 13221568645) (lf 13221568645)) (node (lf 12148121765) (lf 1080962874132480052) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167501956) (lf 909828288926007304) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459)) (node (node (lf 1695889) (lf 119856096428122) (lf 1695889) (lf 1695889)) (node (lf 95119165653132) (lf 1026926274868330560) (lf 95119165653132) (lf 95119165653132)) (node (lf 981897982156300426) (lf 76972793921548) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577781943)) (node (node (lf 117110136283269) (lf 1008922875233206300) (lf 117110136283269) (lf 117110136283269)) (node (lf 99517816152213) (lf 1026943874033811532) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232775721031) (lf 891813892429758502) (lf 52232775721031) (lf 52232775721031)) (lf 3178785)) (node (node (lf 2080595991) (lf 1117015864433901612) (lf 2080595991) (lf 2080595991)) (node (lf 12953575599) (lf 1080990369439416422) (lf 12953575599) (lf 12953575599)) (node (lf 123160269275294) (lf 972885278631592004) (lf 123160269275294) (lf 123160269275294)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1035937874518523976) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 9150485880549023481910) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 927851487757353094) (lf 8781541966586139164680) (lf 927851487757353094) (lf 927851487757353094)) (lf 7449927727)) (node (node (lf 2214731785) (lf 136354475368568) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 8855355999663247949896) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 8781442893991406600212) (lf 5436465227) (lf 5436465227)) (lf 7919747134)) (node (node (lf 12416458903) (lf 1035951070067343388) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 1008926177526235220) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865737) (lf 101166881570864) (lf 66526426865737) (lf 66526426865737)) (lf 3260715)) (node (node (lf 1318945) (lf 7822284277342989189172) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 6051162634893771505672) (lf 106115624272048) (lf 106115624272048)) (lf 15369789603) (lf 1116978477548142599)))) (node (node (node (node (lf 1106053) (lf 1026919680415924276) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9150503893848021368884) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 675614716265152520) (lf 46734412128323) (lf 46734412128323)) (lf 57731273252903)) (node (node (lf 1155085) (lf 1035944469373550603) (lf 1155085) (lf 1155085)) (node (lf 96768164659336) (lf 1026943872557416502) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933166948361) (lf 7969660049559096819724) (lf 48933166948361) (lf 48933166948361)) (lf 16175186096)) (node (node (lf 10403094675) (lf 9150359765465805717532) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 9150566955237920948296) (lf 12953460909) (lf 12953460909)) (node (lf 101553901283135817486237712) (lf 828750302701420570) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244301)) (node (node (lf 10404098780955983101962) (lf 7822284272944942678060) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622839) (lf 125359358771286) (lf 16711622839) (lf 16711622839)) (node (lf 423388398255423514) (lf 1071964475802632260) (lf 423388398255423514) (lf 423388398255423514)) (lf 3162443))) (node (node (node (lf 872488965) (lf 123157516566535) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 1026943872423198772) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840344261) (lf 828753600028393480) (lf 125907840344261) (lf 125907840344261)) (lf 62129454243941)) (node (node (lf 253969) (lf 131950724382806) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8855337980866691924032) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 828753600296828940) (lf 50033081294923) (lf 50033081294923)) (lf 991351)) (node (node (lf 10537312403) (lf 1008911880116764700) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 954875276960628812) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 891800692518862880) (lf 48933972369429) (lf 48933972369429)) (lf 3162391)) (node (node (lf 88521223397525) (lf 8486457131592242069548) (lf 88521223397525) (lf 88521223397525)) (node (lf 12752142506) (lf 1080987070501879898) (lf 12752142506) (lf 12752142506)) (node (lf 1679517) (lf 122058139566174) (lf 1679517) (lf 1679517)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 11074183301) (lf 11074183301)) (node (lf 15369412773) (lf 7527136373262611120182) (lf 15369412773) (lf 15369412773)) (node (lf 47834058006599) (lf 1071957875511640072) (lf 47834058006599) (lf 47834058006599)) (lf 60480320782378)) (node (node (lf 1302663) (lf 1117012562409111563) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 8412697187890150195264) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 7305604288900155785236) (lf 44535388921925) (lf 44535388921925)) (lf 66528373178456)) (node (node (lf 10256632915856606773254) (lf 9150539909450900865052) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517749035156) (lf 8486529206778466173004) (lf 99517749035156) (lf 99517749035156)) (node (lf 47834326425623) (lf 999900283486847014) (lf 47834326425623) (lf 47834326425623)) (lf 3326241)) (node (node (lf 6375596055) (lf 7379517383576880857140) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 8855473108646722584676) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179297) (lf 972886378143219782) (lf 123710025179297) (lf 123710025179297)) (lf 774704900767711243))) (node (node (node (lf 1188989884648439812) (lf 1117002666804314119) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15503646887) (lf 9150503894947532996662) (lf 15503646887) (lf 15503646887)) (node (lf 1035941177349128326) (lf 74773770665992) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 131957436235982)) (node (node (lf 5436088337) (lf 1117018059967332363) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1008922878185996360) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 891794095449096212) (lf 5302214727) (lf 5302214727)) (lf 3187075)) (node (node (lf 14564139159) (lf 9150611967044938924060) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841239) (lf 1035951073825439828) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622493385) (lf 891809488611885104) (lf 123709622493385) (lf 123709622493385)) (lf 3244337)) (node (node (lf 1297054836638056464) (lf 864790091615698996) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1597507) (lf 828739306377019400) (lf 1597507) (lf 1597507)) (lf 57731139264549) (lf 900814492802809900))))) (node (node (node (node (node (lf 155653) (lf 1116987273641295879) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 1008916279773954100) (lf 15100813471) (lf 15100813471)) (node (lf 13356277955) (lf 5534689829625983565832) (lf 13356277955) (lf 13356277955)) (lf 55531914428452)) (node (node (lf 13490069641) (lf 112159515033676) (lf 13490069641) (lf 13490069641)) (node (lf 12416508069) (lf 954863183674900534) (lf 12416508069) (lf 12416508069)) (node (lf 40136939708425) (lf 5903624713299868942348) (lf 40136939708425) (lf 40136939708425)) (lf 131407076245678)) (node (node (lf 10805715081) (lf 1117019160754192486) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 9150539933640156676168) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 891813891356016662) (lf 7449862223) (lf 7449862223)) (lf 3293443)) (node (node (lf 12416458889) (lf 9150666010240467468316) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 8855464092651374805076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 882809992917844030) (lf 16711885013) (lf 16711885013)) (lf 3178821))) (node (node (node (lf 1204359) (lf 1080962875944468532) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 8855392017465150701620) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 6125012661583527231496) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567)) (node (node (lf 81000834017446539126980612) (lf 1080980468130512980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 8486529194683838267446) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745161) (lf 828747003226963980) (lf 57730333745161) (lf 57730333745161)) (lf 811091)) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 1117015866312949832) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 882790194729222170) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 14698143899) (lf 8412616112101741101100) (lf 14698143899) (lf 14698143899)) (node (lf 1515701) (lf 1035953265466703958) (lf 1515701) (lf 1515701)) (node (lf 120410684874907) (lf 108864000032838) (lf 120410684874907) (lf 120410684874907)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 1080963975456096310) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 8486529193584326639668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 7969741112153366380552) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755017)) (node (node (lf 647199) (lf 123159932780555) (lf 647199) (lf 647199)) (node (lf 26391299260428) (lf 954868679890862144) (lf 26391299260428) (lf 26391299260428)) (node (lf 99739700883462732043010058) (lf 101164465848332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974935)) (node (node (lf 12147990677) (lf 1008916278163341340) (lf 12147990677) (lf 12147990677)) (node (lf 1466531) (lf 9150539935839179931724) (lf 1466531) (lf 1466531)) (node (lf 46734747664404) (lf 101166076461092) (lf 46734747664404) (lf 46734747664404)) (lf 3326231)) (node (node (lf 88521223348365) (lf 1080958476085805100) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 1117012562409242714) (lf 1564735) (lf 1564735)) (node (lf 6376054863) (lf 891820483728162884) (lf 6376054863) (lf 6376054863)) (lf 3342687))) (node (node (node (lf 188423) (lf 109960223178824) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 900819986804178998) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8191237149027105013768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856929839)) (node (node (lf 1695919) (lf 126458870685798) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 8486529200181396406336) (lf 7449468971) (lf 7449468971)) (node (lf 42336164282380) (lf 7231844334202947633172) (lf 42336164282380) (lf 42336164282380)) (lf 16712122552)) (node (node (lf 12282224791) (lf 85769021210652) (lf 12282224791) (lf 12282224791)) (node (lf 531458844581576742) (lf 9150666036628746534988) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 4353854988144777773078) (lf 909818389563260966) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227943)) (node (node (lf 14966595743) (lf 1008906384169156660) (lf 14966595743) (lf 14966595743)) (node (lf 4362584112) (lf 1117019159479009382) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 1071975465952673872) (lf 7181475939) (lf 7181475939)) (lf 918820095219302428)))) (node (node (node (node (lf 155659) (lf 819754091852234763) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 8855337974269622157364) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 666607517010395144) (lf 13624729795) (lf 13624729795)) (lf 15369781412)) (node (node (lf 221195) (lf 981901276328181844) (lf 221195) (lf 221195)) (node (lf 12416508041) (lf 1026920777310191670) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 6493920523659648335884) (lf 57730333745223) (lf 57730333745223)) (lf 62129856716849)) (node (node (lf 1204243) (lf 1117024658043895920) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 1035937872303800392) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966972615) (lf 101165136936982) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 828750302433935496) (lf 810742498040643628) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288719541) (lf 9150621005030519259220) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 999903583229689918) (lf 16711885001) (lf 16711885001)) (lf 3342661))) (node (node (node (lf 1335435) (lf 900819985864507399) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 1035926877187522612) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 7305631303900850290696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407143297191)) (node (node (lf 6346382602072256233604) (lf 15033491542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994736874783047434250) (lf 9150666024534118629430) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119310502109321) (lf 6272613637970259607564) (lf 119310502109321) (lf 119310502109321)) (lf 2023651)) (node (node (lf 1220629) (lf 819740899860201500) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 9150611991234194735176) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 747685504442744864) (lf 6107586627) (lf 6107586627)) (lf 3326223)) (node (node (lf 18143888236565) (lf 7822338316140471222316) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1117019159478976598) (lf 16711688377) (lf 16711688377)) (node (lf 1794253) (lf 118759604551760) (lf 1794253) (lf 1794253)) (lf 3293521))) (node (node (node (lf 4630814725) (lf 900825483422728203) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 1035926877456089140) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 7453250292487068925960) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642313)) (node (node (lf 1187975) (lf 1035947767908483083) (lf 1187975) (lf 1187975)) (node (lf 96768634470564) (lf 8855392024062220468288) (lf 96768634470564) (lf 96768634470564)) (node (lf 120410282221763) (lf 909804095912099852) (lf 120410282221763) (lf 120410282221763)) (lf 7986667575)) (node (node (lf 14295670933) (lf 9150485866255372320796) (lf 14295670933) (lf 14295670933)) (node (lf 3557179412) (lf 1117004865827684428) (lf 3557179412) (lf 3557179412)) (node (lf 119311307415701) (lf 828759099599880230) (lf 119311307415701) (lf 119311307415701)) (lf 3277083)) (node (node (lf 2214846487) (lf 1026943871886327852) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 1080989269927788644) (lf 4362592287) (lf 4362592287)) (node (lf 1008928926708908190) (lf 972885277557784644) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342697))) (node (node (node (lf 1237127) (lf 1026930672914726919) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 8486403093894271664182) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 7969885227341442498568) (lf 127007083520195) (lf 127007083520195)) (lf 7449960551)) (node (node (lf 2214731789) (lf 136354475212807) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 918844280918343752) (lf 11879702699) (lf 11879702699)) (node (lf 13758931085) (lf 828753600833699860) (lf 13758931085) (lf 13758931085)) (lf 7986864223)) (node (node (lf 10134659209) (lf 981870487788011548) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957911) (lf 116555346788436) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603593) (lf 101166478917674) (lf 48934106603593) (lf 48934106603593)) (lf 3162411)) (node (node (lf 12819095703) (lf 8855256909476329340980) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389089) (lf 5534653800828964536328) (lf 106115691389089) (lf 106115691389089)) (lf 7181459491) (lf 1035913685531148316)))) (node (node (node (node (lf 548883) (lf 981883684142137396) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 1008918478797242420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 7231799291609604079624) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 1269899) (lf 123159530528852) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 1008926175512969270) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874309) (lf 7305577262904345001996) (lf 57729796874309) (lf 57729796874309)) (lf 62129789599792)) (node (node (lf 5570207763) (lf 7084324429206577840156) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 1008926176720928840) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 891795196571336726) (lf 62127843418185) (lf 62127843418185)) (lf 3326217)) (node (node (lf 972878685320429704) (lf 1008906383632285740) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 123159932780630) (lf 12953526455) (lf 12953526455)) (node (lf 51683154083914) (lf 972885284000301124) (lf 51683154083914) (lf 51683154083914)) (lf 3260743))) (node (node (node (lf 1597603) (lf 954863182198259719) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 1008926175378751540) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 6493992579054663139336) (lf 125907840311491) (lf 125907840311491)) (lf 1071983720075411622)) (node (node (lf 7527046286980775231620) (lf 7114244107) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 118760746303624) (lf 7453205258689818394636) (lf 118760746303624) (lf 118760746303624)) (lf 1859763)) (node (node (lf 46732801187861) (lf 819740901202378780) (lf 46732801187861) (lf 46732801187861)) (node (lf 11289650596080848748562) (lf 1080973869248757832) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14698569923) (lf 972878685319921696) (lf 14698569923) (lf 14698569923)) (lf 3277077)) (node (node (lf 17594132414476) (lf 954857684774584364) (lf 17594132414476) (lf 17594132414476)) (node (lf 12819259547) (lf 1026943874973335642) (lf 12819259547) (lf 12819259547)) (node (lf 1843357) (lf 999917876880851032) (lf 1843357) (lf 1843357)) (lf 3227993))) (node (node (node (lf 10000375941) (lf 123158188318784) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 1116991671688314932) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 101164197216264) (lf 1630279) (lf 1630279)) (lf 58830516477995)) (node (node (lf 1302667) (lf 1080983764853276683) (lf 1302667) (lf 1302667)) (node (lf 96768634421388) (lf 1080969471202082880) (lf 96768634421388) (lf 96768634421388)) (node (lf 981896882577490058) (lf 6272586620770541846548) (lf 981896882577490058) (lf 981896882577490058)) (lf 136356019617974)) (node (node (lf 7822230220957683957892) (lf 8412670146501176623132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101167217918116) (lf 1035951073288568908) (lf 101167217918116) (lf 101167217918116)) (node (lf 52232775720983) (lf 909828290939273254) (lf 52232775720983) (lf 52232775720983)) (lf 3211553)) (node (node (lf 4228112411) (lf 9150620983040286703660) (lf 4228112411) (lf 4228112411)) (node (lf 12953575583) (lf 1117019166458445926) (lf 12953575583) (lf 12953575583)) (node (lf 122610177917086) (lf 972886377069412422) (lf 122610177917086) (lf 122610177917086)) (lf 3252619))) (node (node (node (lf 1188959098322862084) (lf 1035937874786959432) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 909801896888844296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 110620845065368920025317422)) (node (node (lf 3288473609) (lf 1035953267949748324) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 9150503904843137646664) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 101165002522644) (lf 5436465223) (lf 5436465223)) (lf 7919616062)) (node (node (lf 14563942551) (lf 1080987066341130268) (lf 14563942551) (lf 14563942551)) (node (lf 135802102669479) (lf 8855419056655101018196) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549287205854937160) (lf 972878686393663536) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3309867)) (node (node (lf 35736342749213) (lf 864790090273521716) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624272032) (lf 6124949611188743929864) (lf 106115624272032) (lf 106115624272032)) (lf 15504007363) (lf 1116978477548142603)))) (node (node (node (node (lf 1138821) (lf 1035926879670681652) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1008922876843819060) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 7969669054559328321544) (lf 55530505150531) (lf 55530505150531)) (lf 65428391780423)) (node (node (lf 42333143932933) (lf 1035944471856726100) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166211170440) (lf 1035951071812173878) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 8191020978444014092300) (lf 57729259970569) (lf 57729259970569)) (lf 1974448)) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 1026943873765376072) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540220432) (lf 7231844337501482516506) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 1008911881190506540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 126458870415446) (lf 16711622839) (lf 16711622839)) (node (lf 14967070875) (lf 909835988728627270) (lf 14967070875) (lf 14967070875)) (lf 3195211))) (node (node (node (lf 1409359877) (lf 123157517230134) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1035951071677956148) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 7231871349203642138632) (lf 112713432342661) (lf 112713432342661)) (lf 66527500755045)) (node (node (lf 647185) (lf 136347495612423) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 9150485886046581620800) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829174317131) (lf 7453250294686092181516) (lf 58829174317131) (lf 58829174317131)) (lf 8121147495)) (node (node (lf 12147925139) (lf 8412580074508629049372) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1008922878454431820) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 891800694129475616) (lf 46734814781461) (lf 46734814781461)) (lf 3211543)) (node (node (lf 88521223397517) (lf 8855392013067104190508) (lf 88521223397517) (lf 88521223397517)) (node (lf 12752142490) (lf 1117015867520909402) (lf 12752142490) (lf 12752142490)) (node (lf 1008926177527169180) (lf 130854232637544) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3211615))) (node (node (node (lf 13221666949) (lf 1080969473014235200) (lf 13221666949) (lf 13221666949)) (node (lf 15369281669) (lf 7822284278442500816950) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 7305766411889671651336) (lf 56630687899719) (lf 56630687899719)) (lf 58830449360938)) (node (node (lf 1433735) (lf 1117012563684425818) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 9150566950839874437184) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 7453178241490100633620) (lf 44535388921869) (lf 44535388921869)) (lf 8121139304)) (node (node (lf 10256777031044682629126) (lf 981870486714236956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101167217803412) (lf 9150611993433217990732) (lf 101167217803412) (lf 101167217803412)) (node (lf 65427317907527) (lf 101166210678822) (lf 65427317907527) (lf 65427317907527)) (lf 3227941)) (node (node (lf 6375858207) (lf 7527091336166825705524) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 9150621013826612281444) (lf 12819292319) (lf 12819292319)) (node (lf 15101272225) (lf 999907975907491910) (lf 15101272225) (lf 15101272225)) (lf 810733698323546123))) (node (node (node (lf 1188989885118226438) (lf 1117002667811340360) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 127005875298467) (lf 954863182332723254) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 972852293282758664) (lf 1646665) (lf 1646665)) (lf 131957436235950)) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 8412670170690432434248) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 891794097059708948) (lf 6375989323) (lf 6375989323)) (lf 3195139)) (node (node (lf 10805747849) (lf 8855473069064303984668) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 123159530258516) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 972874282441506864) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 10625612834976808796176) (lf 9150449850652492824628) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294659) (lf 7305541231908302716936) (lf 4765294659) (lf 4765294659)) (lf 55531981545509) (lf 123156845395979))))) (node (node (node (node (node (lf 286725) (lf 1116987274648551468) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 8412616116499787612212) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 5682263782215928414216) (lf 13624713411) (lf 13624713411)) (lf 57181383196708)) (node (node (lf 13490069641) (lf 1080976070084001868) (lf 13490069641) (lf 13490069641)) (node (lf 11208532105) (lf 8855392018564662329398) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852103) (lf 6051198665889813790732) (lf 48933703852103) (lf 48933703852103)) (lf 1974385)) (node (node (lf 11879456905) (lf 131950724382826) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 981894675970048072) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 101165136740374) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 14563942537) (lf 6715425585324827770924) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 9150611997831264501844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 891817192172601406) (lf 136904298930377) (lf 136904298930377)) (lf 3195205))) (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 9150539922645040398388) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128261) (lf 6272586614173472079880) (lf 46734412128261) (lf 46734412128261)) (lf 127008828350631)) (node (node (lf 81000834017453136398098442) (lf 1117009264881107028) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58826892337187) (lf 8855464076158700388406) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502125765) (lf 7231817308207136849932) (lf 119310502125765) (lf 119310502125765)) (lf 811059)) (node (node (lf 12013756563) (lf 7379517370382741323804) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 8486529204579442917448) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 891797393983979546) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 14698111123) (lf 8486403088396713525292) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 1080989262411497558) (lf 16711622837) (lf 16711622837)) (node (lf 999919527894007962) (lf 1071965575314260038) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 1116992772206690358) (lf 4630618117) (lf 4630618117)) (node (lf 11611185315) (lf 1026919678201331764) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 8191102041038283653128) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642341)) (node (node (lf 647215) (lf 123159933182042) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1008922877649125440) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 1071957875780075532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974903)) (node (node (lf 14295474325) (lf 8412616103305648078876) (lf 14295474325) (lf 14295474325)) (node (lf 1466515) (lf 123158993223756) (lf 1466515) (lf 1466515)) (node (lf 48384216432660) (lf 891802891542118436) (lf 48384216432660) (lf 48384216432660)) (lf 3162395)) (node (node (lf 720662262378037388) (lf 1116987273641639980) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 9150666044325327929434) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913148743045081579550) (lf 7969885260326791331908) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178857))) (node (node (node (lf 319495) (lf 981894679258415176) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8043681236124437119030) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 882780300735184904) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7584211047)) (node (node (lf 7600842271574581133446) (lf 126458870415371) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243495) (lf 1026926275271098432) (lf 4228243495) (lf 4228243495)) (node (lf 43985633050636) (lf 7305631310497920057364) (lf 43985633050636) (lf 43985633050636)) (lf 136905708208312)) (node (node (lf 100615985488019) (lf 1080949679992782876) (lf 100615985488019) (lf 100615985488019)) (node (lf 531458844581576726) (lf 981901273039814740) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 4353827965996922093590) (lf 999890383050244134) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3260711)) (node (node (lf 10671579287) (lf 8412535051706494795828) (lf 10671579287) (lf 10671579287)) (node (lf 4362584096) (lf 9150666050922397696102) (lf 4362584096) (lf 4362584096)) (node (lf 6778806307) (lf 122052770775120) (lf 6778806307) (lf 6778806307)) (lf 981870490002604060)))) (node (node (node (node (lf 286731) (lf 900818890580885556) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 9150485879449511854132) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 666607518621007880) (lf 14161600707) (lf 14161600707)) (lf 125909249589412)) (node (node (lf 352267) (lf 123159530078215) (lf 352267) (lf 352267)) (node (lf 12416589989) (lf 1035927976699150390) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 828743704692031500) (lf 48933166964745) (lf 48933166964745)) (lf 62129454063665)) (node (node (lf 1543675923) (lf 1117024657037197323) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 109958277021768) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040714439) (lf 1071957876451164182) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 972865490509791368) (lf 9150395803058917769260) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12416639157) (lf 1080980466318524500) (lf 12416639157) (lf 12416639157)) (node (lf 1117015867454554312) (lf 104465953521726) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162439))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 98963160743988) (lf 15235113123) (lf 15235113123)) (node (lf 97926681115941660810297348) (lf 720650712538939400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 135805189808295)) (node (node (lf 7526974222789667537028) (lf 15033090059) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611234467) (lf 7822320312737077985344) (lf 11611234467) (lf 11611234467)) (node (lf 118760746303684) (lf 828750301761896460) (lf 118760746303684) (lf 118760746303684)) (lf 2023635)) (node (node (lf 29139004465171) (lf 1008906382558543900) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 1035937872572366920) (lf 3691421747) (lf 3691421747)) (node (lf 6107586579) (lf 7305703374689027883040) (lf 6107586579) (lf 6107586579)) (lf 3178773)) (node (node (lf 18143888236557) (lf 918828887755554860) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 131948912394326) (lf 16711688377) (lf 16711688377)) (node (lf 1794205) (lf 122058139484240) (lf 1794205) (lf 1794205)) (lf 3342673))) (node (node (node (lf 9463472261) (lf 900825487919087680) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 8855473082258443518004) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 8191120055436793167880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282160193960349040712)) (node (node (lf 1302673) (lf 1035947770391609434) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 9150539929242110165056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 909804097522712588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791)) (node (node (lf 99516339626117) (lf 9150503880653881835548) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140413874196) (lf 1008926176989364300) (lf 29140413874196) (lf 29140413874196)) (node (lf 972894631594852500) (lf 855785095410728998) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293467)) (node (node (lf 4228128799) (lf 1035951071141085228) (lf 4228128799) (lf 4228128799)) (node (lf 4228309039) (lf 1117018066946818148) (lf 4228309039) (lf 4228309039)) (node (lf 123160269373598) (lf 999906875724660804) (lf 123160269373598) (lf 123160269373598)) (lf 3285391))) (node (node (node (lf 1368199) (lf 1026930672914726923) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 900819988146356278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 8191246156226359771144) (lf 127007486189767) (lf 127007486189767)) (lf 7449960527)) (node (node (lf 3288473613) (lf 136354475335800) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1008918480139419720) (lf 11879702695) (lf 11879702695)) (node (lf 112713499443340) (lf 6494019607249497178132) (lf 112713499443340) (lf 112713499443340)) (lf 7449862207)) (node (node (lf 14563860629) (lf 9150566931048665137180) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091751) (lf 1080980466318360660) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 891806190077001770) (lf 66526426882133) (lf 66526426882133)) (lf 3195179)) (node (node (lf 14966579351) (lf 9150404814656219037748) (lf 14966579351) (lf 14966579351)) (node (lf 106115691323553) (lf 5682227753418909384712) (lf 106115691323553) (lf 106115691323553)) (lf 15504023779) (lf 85769020735499)))) (node (node (node (node (lf 548899) (lf 123157383012404) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 918833287144243252) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 7305586267904576503816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135)) (node (node (lf 1400971) (lf 1026937269984591883) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 8412697182392592056374) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 7453151215494289850380) (lf 44535120437257) (lf 44535120437257)) (lf 1974510)) (node (node (lf 1812127763) (lf 7822194192156302082076) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 8412697192288196706376) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418129) (lf 82470352060438) (lf 62127843418129) (lf 62127843418129)) (lf 3178765)) (node (node (lf 972878685320413320) (lf 9150404810258172526636) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184567) (lf 1080983764853276758) (lf 136902151184567) (lf 136902151184567)) (node (lf 51683154083866) (lf 999906881764573252) (lf 51683154083866) (lf 51683154083866)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 954863182198259723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 981883681927544884) (lf 55528357404707) (lf 55528357404707)) (node (lf 125908377182403) (lf 8191093033839028895752) (lf 125908377182403) (lf 125908377182403)) (lf 1108012517094375590)) (node (node (lf 139275) (lf 9329000534) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 8486403099391829803072) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746287240) (lf 7231862344203410636812) (lf 118760746287240) (lf 118760746287240)) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 8855256896282189807644) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282405043) (lf 1117002666804592712) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1071957877122252832) (lf 14698569875) (lf 14698569875)) (lf 3293461)) (node (node (lf 15944663597068) (lf 1008922876306948140) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819194011) (lf 1035951074228093018) (lf 12819194011) (lf 12819194011)) (node (lf 1745101) (lf 118759604682840) (lf 1745101) (lf 1745101)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 123158187737099) (lf 11074117765) (lf 11074117765)) (node (lf 15369347237) (lf 9150666023434607001652) (lf 15369347237) (lf 15369347237)) (node (lf 47833655337027) (lf 999900281473581064) (lf 47833655337027) (lf 47833655337027)) (lf 60480320979018)) (node (node (lf 1433739) (lf 1080983766665396314) (lf 1433739) (lf 1433739)) (node (lf 1433647) (lf 1116998268757917760) (lf 1433647) (lf 1433647)) (node (lf 981897982089117834) (lf 828747003763834900) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929)) (node (node (lf 1237015) (lf 8486457122796149047324) (lf 1237015) (lf 1237015)) (node (lf 101167217918100) (lf 123158993387596) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106488855) (lf 101166210482214) (lf 48934106488855) (lf 48934106488855)) (lf 3244321)) (node (node (lf 6375596059) (lf 1116987273641803820) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 136354475212906) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321433) (lf 999907975236288582) (lf 15101321433) (lf 15101321433)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 109960491778120) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 1008918478931460150) (lf 15503515811) (lf 15503515811)) (node (lf 1035937878814244998) (lf 972852292208951304) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507192058063)) (node (node (lf 5435957257) (lf 1080989264223535204) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 954873077937373256) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 7453367392674450538516) (lf 6376005711) (lf 6376005711)) (lf 7382745150)) (node (node (lf 12416376969) (lf 1117015863360159772) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 9150566961834990714964) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248486510664) (lf 1071957878195994672) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3178801)) (node (node (lf 35736342732817) (lf 1008911881727377460) (lf 35736342732817) (lf 35736342732817)) (node (lf 869299194036617376) (lf 6272523563778688778248) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504007331) (lf 1116978478823964700)))) (node (node (node (node (lf 1204357) (lf 98965375500340) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 8412670159695316156468) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 8191029983444245594120) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231)) (node (node (lf 42334217805837) (lf 116557561544788) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 123157516992566) (lf 101166882275464) (lf 101166882275464)) (node (lf 57730333810761) (lf 666609717644263436) (lf 57730333810761) (lf 57730333810761)) (lf 974947)) (node (node (lf 14161191059) (lf 7084360458003596869660) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607917) (lf 1035951073020133448) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716465226540187664) (lf 7305631313796454940698) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293453)) (node (node (lf 10404368998033136959498) (lf 9150449846254446313516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 15033253974) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 108863999836230) (lf 122610245066955) (lf 122610245066955)) (lf 3244363))) (node (node (node (lf 2483101701) (lf 123157516566539) (lf 2483101701) (lf 2483101701)) (node (lf 55528357404677) (lf 123157382774836) (lf 55528357404677) (lf 55528357404677)) (node (lf 125908377215173) (lf 7305658325498614562824) (lf 125908377215173) (lf 125908377215173)) (lf 57731273498697)) (node (node (lf 385035) (lf 136348502523990) (lf 385035) (lf 385035)) (node (lf 26391299309604) (lf 1008918479602548800) (lf 26391299309604) (lf 26391299309604)) (node (lf 50032947060803) (lf 7453277316283856453644) (lf 50032947060803) (lf 50032947060803)) (lf 8121147479)) (node (node (lf 14295408787) (lf 9150449837458353291292) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 8412670172889455689804) (lf 1499315) (lf 1499315)) (node (lf 48933972254741) (lf 87967910199328) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 10805813403) (lf 9150539918246993887276) (lf 10805813403) (lf 10805813403)) (node (lf 12752076954) (lf 9150612001129799385178) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 891817185193279550) (lf 1826911) (lf 1826911)) (lf 3244383))) (node (node (node (lf 13221798021) (lf 918844284475113544) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1008911881861595190) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687883331) (lf 7305793433487435923464) (lf 56630687883331) (lf 56630687883331)) (lf 1957999)) (node (node (lf 1695879) (lf 125359358771207) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1026943873228505152) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8781343814799604269076) (lf 42336231399437) (lf 42336231399437)) (lf 8121139288)) (node (node (lf 10256777044239291965446) (lf 123155771998236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 1035940071595622476) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1071957877524906022) (lf 52232641372183) (lf 52232641372183)) (lf 3309861)) (node (node (lf 10805829787) (lf 7822239241346715402292) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 1080989262411546724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958062240) (lf 1071965570348154950) (lf 123709958062240) (lf 123709958062240)) (lf 810733704162213916))) (node (node (node (lf 1122437) (lf 1117002668079775816) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 1008922876978036790) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 999873891047030792) (lf 44535120453701) (lf 44535120453701)) (lf 1080995317645164718)) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 8486457146985404858440) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 909808493958610964) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 14563942549) (lf 9150620974244193681436) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322663) (lf 1080987070099226708) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 96764003221552) (lf 15101272277) (lf 15101272277)) (lf 3326257)) (node (node (lf 1297071879269629968) (lf 7527172400960118521908) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 5033730115) (lf 630578719991365640) (lf 5033730115) (lf 5033730115)) (lf 57731139018789) (lf 1026915282369413164))))))
set_option maxRecDepth 524288 in
private def p30690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e3e1875e866b1f3c19a47878f9e1f023c0c7cf0f6d1d663e787588dfb1f6437e47058fb21e1a19ac7810669006638280188e071c0c00c46ff8dfe006237ec6fd00311be637c80189ceb019c73a4e93822e01947494eab83963aaa71ec0971c79133e04c84ce816b024c05a40b1812602c26fec06f1bf9134604c84d089ab026426a428180de0a02159c097056511d6038847482d301b40b440af812602ba056c093015902ce04980b29bf702546fd41a9812a06a223bc07108ed11e603884789e4b1b3c3714e1b881a386a6f9c06f1be53aae0468111035a066a674c0f51d5532d665a81af035a325a65accb5036233a23bcc2dd01f20f8c187474d811e07543a6819a8edf1de43b7447b80e211ea3a6c74d05593b462ed877383ca174a3a6c7730e991da676887688f471e0c3d14f238e2e1d1e3eb87469d87006476187689e43043c0ad4f1f8066114278ec1e101cd3c6e0b1812a9d6f3adc15647298d8a1bca137c06704dd032639480c89e33019c1b187929e2f14a47004f15862e039a789c31901cd1cd63e787349e231a3428d4f0f87c607e2786ce8f0e153c2e3a487909e13001403ac06300e92f063318bc09e0f1c2c03e4f058806132a3c9c793019139d61708e748f3b1f643ce4723812e0bb407344d38132134a03cc06301921c8c3eb870b00f2001c73b43218642039a773c0631dcd3c0e343851e9d470324751815c9dcf3b9c23144d78132135a780c68d0a3d3bfe03782ef01cd3bf624b85189def07540468ef69df70d8c7424ef98a22175277bc11706c63ac277ac6cd0d553bce01d80a49de33acc3b84eef81ea13ec7704eeb89e6018c2018eea9ddb018c775c48b08c93ba63d2851a9dcf002403b472d8e5a0322772c06302b9132e32984ca8f1f1e3c3eb87a50a3d3b8e75987a89dc31244380c0630e013b7e39180c89cef39dc1374ea786c63a9a39dc73b0fae1d4c0ff470f9db61c3c3ea875703fd3b6e0318eda8ef73acc3bd4edd81e601f6031807c9db700fc03a4ed980c63a6276bc3e306253a9e1738e8580c63a9c3e1876904da004c0038e849d4f018c38987431d4d1e4e3c982729d0f032474381fe9dab1cfc3a54e898032032474486fc8eeb1f0c3ba4ed385e61a123c4c7d50f111e663c187989da31f0c3a747258e4a0322745c0c91d16066a703c0c90a3e381c3914ecf85e61a5a766c43304a13b2e75a81f89d933acc38d42a9811e0aa2763c73f0ead1dce3e787729d8b1ebc3c187208e3f1dd43e1871e9d43024c08182cb1d411c1e38387ae9d871f0c3824e71819239c403b472b8e560322760c39907093afe1e483e49d7b0eac1f941c587f204040e247318e621f643864ebb8a4e1aaa75cc5110ba11c2607f87089d6f0324744876e8edb1f5c3b647658faa1d9275ac7571d671f543874eab80ce3aaa758c06501923a8c0b04eaf8ede1de41884eab807a01d238cc7d90e3139ce73983109d43015c0564e6f8fb21dba3c9cea10ec9083610683f88ec3019c75547098126013c056470781921c2439646fb8ec21da437d87070e161e5c73747278e4e0322380c0c90e461c9c37d87010e161e4c737ce6f00f13ab63ea87929d5708741374ea98806157c2344ea780ea00140ad4ea581420c3c38c87798fb21de274fce9f01911cfe3ea873e9d471cfc750c7d50e4d3a7e3948e2302b51df6383877c9cdf002423241c5812607147374e9d8fae1cea74dc065007e03cc74cc0751d2f0324738ce710e153a563e7874c9d033a043b04e9383a6056a748c7d70ec11d263ec87489d1f1f5c3c74e8d8f4a1462745c7491d131f643924e879ce21d4a3b3c0c90e461bec3a981fa8e831d043e787669d0b056c03a8e838e763a063eb870a9cff1d5473ec7d90e61386604c8e189cf71c1c3b44e798bca195a73bc76901921c1c3954e75843a09b2739c0c90eee39c63eb87229cdf01540564e6d8d861bca735c25b1c5d39a628685d49ccf1aec36e4e658d761bca731c6c70de53986192869c9cbf16043714e5d81120a7a72dc6bb0de9396629285429caf1b2422e85629cab0cdc1ab4e53873a1ba2728ce1d006d39360a28e4c9c9f03942e94e4d8672392e1d483569c93055c0c74e47874a3902722c6c70de9390e04484b49c830ce40a683569c7f04a409386b89c7b0bd4159452f8a4e14bc21580190f0a1f5c37c4e3b8d8e0f241b24e398ada38de29285409c6b007c019844a845308a411383c09c670ef41e08097044e0bdc1594e03881a380a718c0990a0e103426b4e2f873e0d52716ce2d18ee12246364e2d9c5231ec2468c6a9c5714340f785cc9c53127c2438c7088e701c42394e278012001400084f5090e155c231815d1c4b1e54711c7cf0e81388619c83549c3f036406f80369c3b08a411586b89c3701c428384729c33142426b4e178d2e1a741798e158a22039a709c1e50b99384636786e88f771f5c3dd4e0f819a036c10a4e0d8b0e1baa705c0e104293826084832a9c0f1f5c3d2424d827a093401b4e0585e61a0a701c0990a0e133a2e7c25b0c25172e2e780e30b9509461318251006d380626185949bff130c2cc4dfd8c5a37ca6fdc129035137e65bf856f174114ce36086de8a6314c429980369bef1b7c351834a9beb160c5064df3845a0bd41404df18a5216526f7cad10ae22aca6f6ca8b0ae229a26f5c51516b1) (ReplayFast.packedGroup 6 0x18fc2f18600a10b198c73c50838866110401b5081874a02240c94f1f803e3c7a83fc3c907cd41f602c80b4a0f7352c6aa86531abd41e60498095040e071a7c5cf8b00ed41de04482a0a0eb162c7fd50738d9617a43555071825a150a837c6cf0dc941b62e188c6a0d7100c744506987561b92833c58b0dcd419610983f8a0c702240ca506184260fd282fc4250a81338e32f86f299af338c66b81af191d417636086dc99c3024c04b831f05a112fe197834c897712ec25f8e88995b17943014ca3812e328c65681af03623382656cca30126025c64581ad19593466261865699ab04b41a64ca38126025c04a8ca31a3206cc66a45a189f6168282dc29107f13b2601d80771d921f3a82cc20707e9415e741815aa0ab016405850538cda39b2828c08f05b21caa827c06704321be2826c61f08cd412e08b8ea2a093024427e87caa08f0b9c0ee8726a08b05241ae504382060b2405850418212078c073503f821240f60f280e6a077143c23c50398c96191c59850378c82191431e8b2aa06b199c59c50338a4e165a818c5e50c0933ce26e84db192533c618483e499df33c4679865319dd3e967d28462a05f040464c502d89ea122c7d284669d5f194c757502b8076137405150298b26131238fc2b901421c7c15450278c5a0a02812c1d3022e066a811cee30a353cfe0258f3ea043025c17b80e68e63126c29f873100ed407e087811719051cc63988138a03b1bf43864ea380ca3a8a76ac1d303363b540ae4ef19de20aa280dc21d0551406602f8036a02f086c15d82a8a02b17d4809c6d30d711dbe16c830f0ede0aa2808c2d904360adc155500f8a06185c232500d8d1a0c4a805c1e7024205a27f7c5071fdd402604f84e6a00f1964802c3c505460eea801c103016140061e88fff867e0eea7fec5e30c053fee1d686ea9ff305141ab425384a60d52473c6630de5226e44d88e69fef10642a04ff5878a0fd27f9c2f707bd3fc628886829fdf103423a4fed8a4a15b42a14feb847a0b0a229c6a70c091126224802308a53fa602c84e91fcf101c2254fe58dc61ab43064fe386720f022cdc5c30b353f8632f86f09fbf0c9434c4fc58d763f127eec25b06b93f6e19783c906cd1026359860d0c16017c204844a9fb30cdc1ac4fd78ade150a7eac6630cb53f4e21f860a9fa317cc01b4fcf811212da7e6c6bb0dbd3f2e19283f89f93150c35086de864317cc2f88036862b0c541904fc78d7e1b7a7e2c56b0dbd3f0e09a81b69f8315bc36f48cd84b60d5244dc08d012216a42d8889b1f6e23327dfc22705653ef6048808f1f713eee1cf835c9f73179432e4fb78a4e16627dac0670f2e3ab473d8fb38e4e003c1374fb1812213fc3e54faf812604040734fad880a129c2394dfb80b202ba2d0c40309223e9a105c50d03be37ec2d0820b0b993eae02080f5093a01da7d4c041090a3e9e2328fa59e1a01da7d1c5a90b6606a400f80ae9f43013c0574dfb8b4237ea7cfc0d301a21a027cec5890bbd3e6e1cc81689f3307641b1815a9f2f03c402384e101493abe15b821b1d5d3e5601f80769f2700cc08e811f08f63e4631186290d713e3e30a84789f1b104420786b89d17023c1718e8a9d6f023c1718eb69f173a041374f899dee112a7c3c2191db63a041364f85866e0d527c1c4f70f953e0603681ed01cd3dfe01d849709c201dc7becec901453c760368f1c9ef7178c3024f7985ca1c9a7bbc591033d3dd627c87ca9ee70f7c19f83c09ee30f540734f6f83e238527b6c3fd08c53dae08c81689ed3185423a4f67806611ca7b2c1fb01463d8e38c87549ec33bdc2274f5f8a223cf27aec50d08f53d6e16d86190d1619d270ac2ff1c293d6628684789eaf1ccc38d4f5580fa3b8c28c4f53894201f47a8ceb503f53d3e2028f4d8a1a11ca7a5c4e101453d260ae8f479c461c0a7a2c40508e53d0e202844a9d8f15540fd8ec702b93d062af81609dd31f2c7744f3f8a7e04e279ec2ff0d053cee0ae8ed503393ce6202847a9e6f185423d4e1d9c3a099279aceb300ed3cce287840508e93cc630d8f2f87fa1192796c2ff1e57143c0734eaf85b23abc1554f2981423c9e782871a9e433acc03e4f059d6601d277ec405089d3bde20584090d713bce03a8e831d253bbe17f83de9ddb0cbc1a54ea581de011415e8ea48717149c20f854087070e0c358838a9d4b022c7524e7780ce39da3c9c0670f2514be296852e9dcb024477746fb80d21bea74dc1cd1d3509360a4824c8e9b0b8c3a64edf81ee3bf276bc4f70a3d3aa616e8ed6899702442654e2981223c126f7c2e71ded1f6627e8ea88faf37bc57147d5839a3c823e9c1cd1dc91f4627a8eec8f9f022c77947cd894238a203dc06300f501de0318076833702340cd426d80ce09b2052c08b01490aae04782aa833b02340ce419f811a067a232c06908c9028604580a0898f0244263446380d2118a234c06908d1119e034846684e3019c138427580ce09d2139c06704e50586032816082bb01940ae415f80ca057a0adc06502b5131604884c48993024426440a38116028a053c08b014d0ab604782ac8dff1f5437f47b58faa1ed23aec7d50eb91cce3ea87328f971f5c76f46f98fae1be23cdc7d70f351e0e3c187d28f8b1e0c3e647c38f061f123dcc7830f711ebe3c187ae8f1b1e0c3c647c18f861f423dbc7c30f95)) (q (ReplayFast.packedGroup 6 0x175c69280f306c2116403a848b090a01bc6b0803d021e11f406f80db0e161c3474e879b1cfa34043e98ccb1ace115c22d84d909d217346b285910989116622c80f30922122c242803d021e11f40308dd11a9201d410c870b0e1a1cdc74e84e90fa6378422b80910df911660308459091612441478d7e88b30734079810f19d20b6c3858eb31d3a3a443e9845d08b63eca1b0c48b092211646698491091601bc6b4823301e600f41b0445981e61244245803d021e01bc0308cb91ad211646a44cb981e6122c06f80db19723b6c3858e9d1a02174c668436180ea06cc01e810f00c21c2c3868e9d1cfa1f5409b83610695116604584589a4b122c2488d3e88b3086422c8edb08ae407222cc219011603ac76d870b1d3a3a44827815d08b2030c13745d7891612140c4847d01be036c01480250b5216cc60b85b50bae06a42678d391b9e34946e5855f0b263cea3afc0430116043c0e68c2b01da1c6c38b873f0dfe1f2c134815a8e6f0334014801b089a02c466585f9056a1cdc3af82448a9700a400d84ed0a9534060ed8cc98abe05725fecbfd00e2340466490df17f9332e0668029003602bc22581ab199534a62d5844a999306246644d2786120fa267eccfd092e12746ec4d15851e1832689c539089533265fe8cc900e234ec03884a31a79332e29c81389993332c5fe84a319920884079803d21da01c40368d14999733245fe822100da01c47b28d1299932ff411080f3019a01c4037806d003606ac0d981ad1996358c6898cc91a4e073405682b51a523a841648d471ade3b6c10c82e11de134a603680711a2601bc6b18d7b1ad633a477d870b1b7e1db41db901b1add332e11081ab17fa128c69481b300e235e4665454b8a96112a6bcc0cd003602bc06d80250b5a06a26b5c07105b60b9c1708d79076e35aa694c1ad00e234a2876c1cd21d943d60e681faa1e701b4035818c9ecb00f40e680f321d93c167828756985706cc6154f23811e087437e4c6d808630ae07680a297fb01ac0388c6b17fa1f346364c178052006c2d890d497fb01ac0388c6b182e088423e80df01b603340148025003615fc2eb85a90b6616d463781a90896133c0578c2b18be31a45fe804b1e4532ce0d98f6498bb010c0768cb2982f01bc038806b187e01b460b8c5101ba036c1cc83ab07be20f41b18c5ca1e3186c16d80f91f6a11a40088017216543be038806b21e243bc62f50f198c2319c23f8c7aa1df31ac24a8c7098c3122463050ed9ea201d2875c2bd014933f667e8dc4a1d3171c3e187448e0f1c1c28e50db8cce0f2473650cf80d643a486790db18a9433e874848b219d43a6035807118a234066808d9e9e1303d416d87cb1d461c2c78450e38e1601d2607cc0f1b8e12946e44c0f8936303a870c4850922123c6e950d980e201ac86c87cd21c2437c63550e1891a123c63d50d9a1b2438c86f50d980e201ac7168c7c8443436411090e0a1cf087473b50e5847a0d42871c4910916378a3b0c2e10ec1438686e90df80e2302a86ec48b0922123c6f150d9844201c40358e2d18e201c40358e2d18fa01c40358e2d090e31ea86ac5b3089533ee03790d48c7331b4631848318f9088611090d919f618e4035818318b118e603584890c7133ee86c8cfb044143661108071030643646cf90db892236c286cc071091634062518da499fb128c6e44cfb80e201ac0c18c50981f125c6ea4c0d8d460d32605cc0b0942128c6ed4c0b9baa12946ec422180e201ac1108c0b19f6128c67e4221981a122c2488d00843f088410f86aa981b01ac6078c0c98c3120c63050d78bde183286ac06b053518e60c18c548c6b18e43568634a1a700442344f57827214e42c74d1f807a01d2659c1b31ead32a66548d1f036232ca654c1b3035a32a2825c6bb0de117462d185d0984708648594c0988061312603c1d320952fc6293854097df2fbc6048beb035e301a5f7cbef17e206c46114bef836606b45f74f5781463d5c09c50d1a03a01da867c07100d631442448c58981f01c40358c0f0912302a7d3c39b217d30c600b80071f4d3086038806d00d630842448c16985b01c40358c31091230b2866c04100ee10b4865c7050e19432636883970dc931fe245848918fd431e76d870b04d61f2a862c07100d612d27d4c3fd1f51430e382842a91670ec486190c51165342e36186670de122ce036807100de36d46d18d0b1ab6155c37486cf1166186c6dd50c581be036c2e9474184ea1d040b050c38762036c06f85d321821b9436788ad2186117447250c38b1a21aa860c0711b4542fe037806d0da20cfc1c450bd8792391285dc301053542e619785251de942de0878ea2a16b17bc31b4e578a4a395a773c7110f2a122c77350b385b639da37dc6fb04dd42c619f83bc9e4703c40eb81b10b263d2c791871ea15f0ff42408462a15b0864855c2e904dd42a628c8f359e6a1ea2853c4f309b6131421587890f3d42962878474a147034c0688684a14313a43a7c407099d1c7e08881b103391c7615c871d03360014009871e8e3b1d3c74a87750e3a0aa400380a0a13f164c0cf471f85b21c7a84ec06503b61caa84dc5a31c0542661708274a12f08b41595095824a05a279dc1d3022e06b479d5093813e06e2848c6a50c09423e211908d8bca1802845c1e3204114f6352853d0c0942262f7860aa10f) (ReplayFast.packedGroup 6 0xc941f951c588323f3a767cecf0d393b4e769869ca3871ad471951c18da60e228dfc56f0ae62c228bec5ef0da645f28dec23d21c146ee1e283c2a37312fc54d51b783e60fa24f4c53313d146d680286f29e270c9c78951b18da246c28d9c56f145146c61cd86e4a35f09ec760453b8a760d328d6c5870dc546ae2b78a8ca3530c0434e51a780ae02d28d2c65f2281468e11e8eeca34308f48cfd0e51f9a14fc818519d8d6241a28cdc4251f72139415d8d24a333435c8cbc63505061a6a8cac23321ad45de7338351069a17fc8bb510ba21645c426851938bd219b432b51918cbe18c28c7c33f07a20ef28c6c6d31afd462e11e8d249f9304b47e450cfa19e0aca161c09f0585462604f84e4a30f015c0575185865e33aa8c1c3e5079229fa8c0d177069d45fe1198301059945f613d8636a2f710948bcc135209945de3548544a2eb197c34b51738ad6413a8b8c50b0d2d45be1e283e499d708cc1a54cdf99be33ac0d78ca0a2db022414d504da09a15128b5c5250a8945a62128546a2cf04d47e451658a4a417a8b1c40d0a0e13428b0c2570599457e2b7895e93c714cc4f1515d805221aa8adc08d01163f0a8acc5c30b29455e323864b1419455636285c30de9394e3688e52a2a7191c325894aa2a3038c1ef514f8c8e192459b514d805221f2425c0291095197634f865ca2970cbc1a751498ade2e6a8a3c6bb226a1b7a8a2c6a90695450e18e82d4a2831b1c89fc3c90de544f635d912b8ae61b7a885c4152255433e17690ce845f08bc8854b6f8ae22dba89dc56f0ae62c3a89cc6411ccd44de2b98b20a26b15bc5cf51338ada2ec2898c43b2111449e8938fcca25f079c09081a8a25b0f244f5512b880e182a894c3c50de5449e2b78a2ea24b170c5cf5123826a149c2a25121811212ca88fc9f10792276a88ec6630cda2cc288dc6630cda2f4a88cc6630cda293a88bc5c3217944562b68a2898170c7434d47cd98161f32889c5c31739444609a81b89dd303f477451078a4a441a18fc31f0d393f5e2928fd69a8f351c0ca510f8d921aaa7f0c6c51fc144362118e38996732cc59a510b844e1832884c56f1f8d441e09a8fd6a20b04d425f5103826a150a308c2610c214406353834c8d4b1a942a050ff930a04d45c950fd8cce39b287dc1df01cd43e625f883ca1ef08cc1a850ef826a0d32876c645179143ae2f0865ca1c304d41a8480f8052203a86fc2570c2543761d5829ea1b300a4430508f8c92423a867c2f90d3142ae18d8ebca153046c0aa50a7826a151a84fc56b0a8d42660ef8214a10f0c7434e504f8a864136354834ca08f0be4340504181ee42a238ec2dd0e393b1e0e88ec69d1707547454f5381ee3d4a75bc1d51d6d30b607b8c2c8ac318f42b0422181da0882773c0f71dcd40e61ff90a6a06f1084843500d81fa4032816c067208d409e07981faa03b03dc8164f938a1e3e4a2b3c6bf0acd30be0498c2ea03701148754f2380ce3c8a630c49118c1303e8708c0e9fbb075c84f4fb38a0641327d1c63d20713d2e0788f4a9f430bc48204ed5822e3b527bfc5b51f45166e294859a9ed703c47bf4ed781f63b5a754c0f91d51132e27f84ca9c5313ec71447d980d21f625ffc4f317fd17460f585d09ecb07ac66845d78206175a615c04318553d5e31d8ffc9e770bf48134eef83e23bba794c39f1fb91f3e07587ce9c7b0ce41dd4e2d811212c270ac61f0df5378628882f901cd373e2f4865c9b9714347d64dbf8122023c7ea4d7f867e0e126bdc3b10dd535e636286f09adf1b3c6b5c3b10dc935a636790689acf1b4c1c48d658d6a18da6b1c0f50df5358674180769a930ce41de4d479ed6065a69fc2b70ef130c628582f90cfd1bee61886fa9a7b1ea47804d3b843a426269cc05b02a9349621290308acf15bc292856696bf3ff430185e516bd345e2e18f1699d31924321864d17b9334e2458cfc9967199c3318b2e9817302c71647cd981631ec3e68c7c98eb281c57e8135128d302e86e8c0a98db18ec32486471665310e5969037164d1f5601d87d4985f01ac07f8e14985b128428f4c2184320b9c1364c1781fe3e82600c5f7006d2ffe1ff84db09892ff61168e3c8fab03ac7944737809a12542ff842c8ba314242e843a987521b9233ec225050119ee33d80e50cf91b6e3478e068baf0b2402c80ac8ac31af436e454b912215bc4564459865e1aaa1b0c61f215500a6036806b00520d846108c1a86c32ff4014806d0916124468b4269837a02ba110c043196501863b1826e805311f422c8c1717fa22b42af856117fa088486790d906c211646008029091215ac45986db11dd00a60c4810f08fa01bc03580610052006c2a5808b008631d46218c2f09f6100c0e681b301da175c26c844b0a7215fc2c281390e6e1cbc74e86f904d21f522ebc0430116043c0e680ed0bae30aa2a5c47d00d6152c5ff4c0181be00a426890d908b20d8486781890442043c5fe806f00d6018426c84e919a630046168c43185e07340d980ed18da175e38d87190e7e175c0ae80c708ae1d7a616c22100860d8486c90cf031203c461681cd196530061b08bfd00d63002669c06b011630065ff8489180133462d181a89997073407c8ea28baf1cf42eb872499730aa43ba90508e6f043c3e5872f1ead175e22d815c88b343bc1b0cbfd044200f486c90cf0312))) (q (q (ReplayFast.packedGroup 6 0x470a8f7ce4d0b5e179490d91ef1392270488b8994a3df16bc72685bb0bca486c915823d23de3bb453b8d17151548ae51a89e5222e28a290dcad915a227dc77a8a5ea3df28d48d18a94a3872d3c2108b14a28b468c53f513d8b7e1bd289bc4c3233544ae1d886e8a24b45142cb51158bca1962795c0711e553bd619785291de93fe67c6847a874f0ce471983a71c413fce20c860a84c70ce41d18262829f16bc0a74ecd84b60e2e1d28e20868b0f141518e3c843f1aec6fc86de829f053c36b8229043d08be1c7835684530ce40dfc3a51ff1053e0df814f146a06845de414f8b7608bc114821f11de053a114c5b9045e06fc0d08a1d0a4e0d120d0c3390715053e19c9245029e4954114860b034218325abc50909a50e2e1d388cc83430684766425184b6183a117cff3043e16e41c582511fe60e2c10f8b570d7608bc895886a96af23bc1174251a1b208be19c822f0342053c92292550c16183421a825087173fcc10f83390b720e2c5be8b73167a130c933819924350e2e7f99125222a2f5c5ab8b21226e0e2a892cb15227a2ef288ac5b91fe6087c19c911524ce0664930913d16b1445657792670332498282cce7d0f21098e7198354829f053c131835a9fe706fc2dc85bb1c9a281450a8a1d146a107c88a8bf0837f0d240df4ed5875a3f2a675d0830c152afe331914091db0f047f983bc90331b0c58646ed86121a4a337c4410c1d0ebe15d84e4837f06fc927822f0c1a0cb467541bf903216e40cc81a30cde0e5c2dd88ed224a06643768a950d8e0ebc0df8bbb0cc61bcc1e29058837f45d40df8ff50de519be0d18199103216e42dd88ed224a46c433746ed8a4e37fc2cb85c3168d19be37688c515b22a5419783c922823bb485e907f1c76414c1f2866f03a247ba376c5271f6e37fc2cb922b157e1bb476a512596e62cf46ff852916d123b65be8bb90a4e23b276ac65108b138e628484d093db107c71c48198b5e087e10f88191485278e29989ec9033087c2dc8a1d221228a21a2c817103248ec0cc8229845e470c1a283472105087e2dd821f045114ee29d9072845308a45de44e384ee18da114c22917ae149c5ac91ff1c0108a62dc8b80843f087c2dc8b7322122e5210fc5bb09c6087c11445eb89ba1a5210fd147224a278c2938dff03563f342b78ed51bfe02340d586bb15160cbc1b4834b069a019c10f80490bd5278e53b89e30a65449619f91470a4e498c7e689e38ade2d1a476d1250b2d17b67768049065e11642f685ea91230eac0cb42298b7208a459e45eb9c021aac6ff81d70bd6044493542298b722df426188951122464c5bd908921ae11042198233246608a40cc91451bfd138e2dd84e30b7249244768a1b141e289c1c58a3891db138c2dd85b924ba492447689e324960e2c8fc524b8a662772476c4e30b724974924853313bd138e92e85bb0b72138c0d5926515462d6459288f111da49345de8bd724d20cbc20f86c71c021aac26184e52496075c2f685eb008604c4935c19b1d2a1c0a932d2650ae644dc9238aef162a130c19791930696465458f52658a6629dc534838b1529138e59e8b8114fe2bec5b98b7d09861b0436f8e670932138a92ec5bb24ba4992934cb59249a2ef46ff8bd6a4cb0cfc9325267a49e38cc8fe8021006a112c30752658b722d649268bbd17ae498e6ff8199045d49862938dfea4bf008401a844aa4bb16e492c525b8dbe1a842a050138bde404a92cd1bf1f99495e12e8612a4ab17cc2f89232a4a71b0435e8a82a4a30cbc3608364a49f1ad42f991fca49b2ef42938b80a49715145c05249948628142b98a1ca48f29fc2b98a68a48748c41dd51bfa48e46fc921524796d22e042b88afaa48b025401691fca4872c942b68ba2845f47f411783c0a48317a43308658a47f18dc31882790d0148f62368634a47728d450a8dff147d48e63268a08a46f0ef41df8097246148d604a8097077d48ce9188037034247f2918c345068e00da917c2ed056548b609c8e7f03f548ae54a8dff14ed48a620384d0a44f0a1437250078bd219b48038e6ca44b1b4c13d85ef0c65488e2619192a39b1afc8e651af8da646ba6bcc5c31af12afe55f914114ed470e30591c30c25488633386410d21487e31b8633243b143c23944e3893e138a90dc59b16d147de15191f68d3f0f1434f52078da20cfc1dd8bfd240d1ca63318728a433110c844469f8cc6195c34f86f2a3930c248e452178466183a90ac3090d29484e11992118bde183a8acc52922b12f7e5ef86470c9a2ca25efcbdf0c962cd2907c05501594836221860aa417468c54f52098b0a3fea903c39d1afd48161458634a407468c4e552018da617dc35c51ff8b862e8a8fec3c1077a47ee17b82b2a3f314cc4ed51f7878a0efa6e2c49f093212346e251f58ae22e6a125c5f304961832606cc0d0dbd47ce2f9824f0c1947c61cc918ca3df03e461151ed86023afa8f5c33f078547a62948b70a3cf149c8f2c52517311d7e033875ea3c71aac1978a76a3c3179422c899488a7114c1a551df8cda1b0c37851dd8b862e6a8c6c27b2319476e8a48fcca3b306c427251d7884a15128eac32d0781474e2af8c9ca3a31aa41a74397867e40041e886d1072e2ff41c251cf8b1a3fea8e6c5710dbd472e32f869aa3930fa48e482c49fa3184c30684451fa147260d98350a38f) (ReplayFast.packedGroup 6 0x6726b3c1d1204d33560908f6491df02bc01184d08e6300f439848e583a60572470c1db1e8122ce1fe8481115b14fc215486b9ab20d8c6c5485581ea01da2b2d0c5229914ae087852b0ac920f607981f91d6a01da40bc4851ba1152e1d5819481bf22b42a588e501be335441e40df8a96239440b80df01b601c403786350cbe174c435836310a921ae2a588e500e20d7c40b88b311de037c06d85d31f9a15542ab90c11b820eac85d4855902e21ac1d5914110a921ae038806f1aa6157c6ad454b916623bc35f86dd116623bc322886b0c7a23847e3806b0ad6152c688c43f096d205e40b856b1c1d3356038806f00da0e646b34817916623bc68883ab07320e9441e8817065e383c2a58cd501b60334036806b031e16e410a4e0f91663f1c4774d11916623bc0368d110a963422688c06d00d6064c0968195029a051c40b8e0f21f201bc036806b07060fbc14f48b39a2222cc038802910d622b42af8555076216346d04d119166037406d806d1f4e20f4957915d0b1a473c456885507be154c1e48d10a55f0ec4038806d1a094ab688a823305460b3280dc30107e53b0e21f9088845f0cdc1174c2184323b0c610500d85be4032617c1f1185d03be077901aa0cf1b441ce9066a18f019c86344bb812212ea74fc0651d3d3e960e692789dcf125c02080768fa73b9c2458e230fa600540028fa4980f023460352ab84ae435a954c60b0496420a953c05d08954a960b4833d06ad4a7e179903e9da73b4c34b514381c2038c3404c0fa53e48040558257228518e66078638a547058c1c452a1863219e434d4445888a495a94fd20104ae0c74309860d05aa1ad435680590b723e2294ec5ef25371b4c13d921ea53303fc05852978be210dc3055015a02a2b3a38ec0ef0e394a56309860d0be2112a949c44724ad4a461c182830c1a1ad43568386a51f1d24386528d838e402c0c652498d764922945c62b0d714a260c18181053d3d0e86b85ef04f64a1c12e8f42a50f1b4c31b5247a48e2a8a80acabd0ada2b5a6cdc33720292b16562856f0ae62ac26cbc095012e0f026c2cd851b2e1bbc6cd527d813249f2942c6af243d4a0e8518698a503017c3054f4b808e3d2a93fc33906ad49f62038036a4f7057400687caa4f3043c0ae42ab8ca60aaa93bd1ff1779451e0679146a4931b14924527585fe1a12939c50d08e93f6e3638fdaa3cb157c6034db59b1636d43778db882a305448f28b76a4e31b4c93186b8a4df00f403b526d880a499a935c38924d3049435c4de7a4c60e126eecddd18fe379a933c33b067a00da931c34124c549960f78194a4c70d0c01b4f0980ce3c2292ec14506b949565718ac70ae62aca8f1c2090bbd35d63618aaa9a6b362c6ba83e31a6944ee5bf8ba10ada2c8a7b8c1ef0705047e08e811f0d712db635d91e28b9317247ce43d387a63dc25b3c571145d2c1e2df8f9c960344ec580857116d92b16557857115892be657c85730ade2c1a57ccb670ae22be2927cfbf1c79493631e8647149d492e3468706a4931b0c5d65245880a11da91dca570c92283a919c63f17cd48ae1cf8fcaa4370bc41ef520ba3860d52903c0f300ed48062da814e8bdb10942f651ef93b208f452b51e98112162425b51e38d8a1b1c54951e18cc635e28d0c79d0f4d452636791aca28f034c2ea4335866a1c0a75dc3c919e117b62118af484c740c45c841518a4e47a20a7cebb02a2053c1318bcf229217b28a2d14916f13aee0a8814f04c62f3c7e38b9a93a317a432c45818a662a321d1c419096505460a88339074628fc4e8833f24150e8e2dc8ebb23de0e8c0a8833f0b5e16044db899513921b0429391e08b0316048a24ebb874617940a8833f06720cb44f28a1d0d8216bc75d8a34980315ac2994b738bea30020a8c5b902a20e8c8a38b7c96d308f4301415182a20e8c2d78b6923dd138e2fb84e296d32da42b791a113812da64db8b6916e6170c8f151ef9f9a0e8a0dfd201006d05462dc81bf143a05448d98fcd02a3098c52183a302a20e941ab51e38d7608f437a83c5077a0d2c0cc86a90b2d476e1c991c6a387092412c8036a3371b4c13d85f508da18da85dc3df05fe0bec31a43a384c6053c5e78263217616bc2dd83a2a26f0eac7e550bb84c62e027fad1db16f139367e38a8c99730d941f2826721752ee6762851891bf09641ad465d85b232e22c0c23d206214fc1a843a7864e1a6a1d1cbd7177a274c89b8b58872f10942118aee84c716040a785ed0b5e16040a783a7072e2a6c5e58bb50a4e098c51d832f20e635a45e442638b02053c5da83a706720e8c1318b9b06ae06ec7fa9154874f16040a783a70b5e2ee45da43a78b02053c54d83a70bdb16e45bc43a78b02053c2dd8b53139a2b7c5e588e311be06ac2d78bb509863afc293926103320e9c51d832f1dda0d3415b865d0bd92ee62c0814f23362e6a2c0c58113a2393451f823d0b5e2ee47768a9f173e466e9038e5f878a45522c0c5af0b020e5c2dd91c31cbe478c4e08b470986466c2dc8b68a3c7179436285290b8638048f18a149cbf179451a8b95152a1b1419785b91cbe1aaa8e1c58106720e8c13181c306ad397e2928b728b0316bc72685bb23de0cfc3689207078a401c2c09155138228a45a3823d1a4a40c45b484211cbe2c222c0ca3513922d3c5db823d1a4a3c948188b730b02)) (q (ReplayFast.packedGroup 6 0x307e06b8c1d81aa0f7a60dcca9195d2fb65f686b120d2241260cc57b01b2025c04a85ef07821ac434e923e982b025c04a8c1107812fe6358923e97ef2fdc5f9cc1517e60adc5fc4c1585720aec61a4c13a30a18325f6c0d701b21a140168281187e186c5f6457b8af618c438f88fd011221fc3248911246a035c06a83df25de23ca608c6b11ac91c7e04b809507621c7c3724c05990e17fc649457b8af618c619f8d968af718c42bd80d701aa30145f6861b120a48d483483de97db035c06c868501ae00b414080991882025c5f68c490c2e23fa602c6b11b2d2fb661c8653189118c604b80950c621c7e35883c08c63025c04a871f0f4218c238fc71f01b2035c340471f812e025438f87a18d6a0f0238fc5a718d21c7c91a857b01aa007401686371b2e0de485d8ce1186635a47b182651186157c61b45a78132025c04a8f0b0b4e1adc1e0471f81b2035438f8c7318d11e7e0d781fa8f2f174c2d485d48e3f48d404c8097012a1c7c6138c4d1826313c2c9879e8e3f1c7c91a80d500561e5c0b4809906e2314a3cbd2350f3e03540158797098605a436983710dca242a3cfc0d5005605a404c80950da60dc41be92870d66169c37288dc8f2f15ec20184fb246a185406a802b0f2e1e84262879f1d5a1d94232848302d20d7c1be8d3b18791e8620184fb0c2a0354015809502d22fb43b5879908ca120c614859318c91e5e2bd840309f648d430a80d5005602543d08c0508fa1e5c2324c058b2248d430a857b01aa00bc015801d012a113460887978f2e39ec6024c11880613ec30a80d5005611a40b483710b6641b462b4c0582d22fb61af837d1a7630942c98c468f43100c27d80d5005e00ac00e84c50f3e3ab43b2846508fa12340b4844f06be0df42d58d3b188a161446e471f8c2a15ec04c8093005e007404a8c1117da307c60c85930a02075c2018c1b098a1e7c3d08ead1d2a11a4232871f0aa611f42418c05183a30542a6844e9837026460c809317da137460d4f0b81b20354639c5a90ba5312e13d86370d6a0e12619c097012a3f8a3ecc7d91e163f725fbcbf718660af4625457b98e635bc2bd890a98d3036406a85d48af7026463488fd11e616cc2bd8889260221fc2108c5e98e74bfc98183b118e54c0e47e863f10fe15ec4795301805e00744448451098616ac46e457b805e00742d984b50af612c2639c6e501b2035c01686d10d0a0a0461fcc730c3230fa97fc9050762314291bd237055e490a91bc037034e48da308c4470c21493608180ae94930ccc097834c948b4934522864114914bf62d18e1284e3086413852fb8d4e0d2a786c07b1e1a370297ccf0d00f54bde7478784a5eb076493c52f381ee3b9a978c4dd20814bbe1099136a5db2bf43238b0299730cbc36383c91dda08cc65c52eb8c7a2e2a459c04b11654ba66ae8d0d06c6363a8e3c39f238d4a3e180928ea5cf104c2cf84d6a5cb14546e852e384be435a970c2570c194a7e288929e8af711442bd844ca5bf0cc41a652dd80c603d416c80c89d4b0f8c16e8ea48ef71dec76d522d821e073491652db8b5216d40d45299809e4a6296cc6630cb1346e28892d0994b4b6468d8ca49f0b0e3c7c252d98366329296bcd870c36353a96ac2e704e54b4e30d92b29c2b140c70a4d1d81d601da66dc1cf01f61cb2658c27b05311b8e2be86e2994f329c0d881ad1961329e65381b31a3932be64a8ce7035e336a652ccaf035a329268dc1b11a353d8e47e8809047a20aa100c0ed036630ac7b18200a5a30bfc34052cf80760282782c03b1e094b3608b815ca597045c0ce52c9a28e039a963c5090b461d3a962c5090e9d20f60e6883c8ef71dec1874e8785ba3a1a961c40309f61192960c03b00ed4afe3be8ea88c13182495a476f84360adc3b7473b839a1cec0ad52bd82da33b23c6c78d0e414aee07d81faa573141c206847aa5673ed42328f8180223d1e00b8e769e47121c28c49b3880e38e2030cf2300c10d961b4836500ca3d1a1ebc393070a0e2414f83d706463e024d8d2b3135b26cc4d68fcc935f081c89b49ad935e4acc4d9856f135a16c44d852b789e6146a95ac05f04c94ace1d886eb0b1626c280dc6b10dc9102e1d2840a9a8b499c01b813d06ad102e12d824b0b9e18341ac840b00ba04f401b436586ca0da40ec815c928b142426747bd8b8e06743a487bc9243239c1e2901a8ac324ec95a89190ac239844ba892112ee399c89c864712e6435c4b849219ad20eb437289730d621ab4717860d124225c411e863b1a891586119894512e61b0c95b8975064a4acc4bb856112e21a6412d865f12421bcc1e2834b065e0fcc1c9892ea5670c9495952b7928a25cc119913912ee4adc7ab8970a56f08cc12d892121923bb449749459ad225dc7338fcd1cc225d43268647128a25c4844843f22bf457c4a94ebd864a3af295ac31b256a25c495992b712ed4ace6b483ad12e60fcc1e290fd25654ade733864725654ad618d8257059a4ac44bb8e670c1a17bc4b9864125671a744ba52b19ad20eb486492af9be60a621c6c38d1ca94ab61c68f84a51f17949568602a2bb017c93e50f98c3e18646d24d6385b6358a788c0fd1e2139c60318e70a18b00f408881ad01e606749478076a183136c39b4fa783b6155493c4f418a0242ba707c4f50aae42ba6e0c4fb0806118a6c5c1110396) (ReplayFast.packedGroup 6 0x5523f2c4db256d1f8e07b84a10f433cd428f471f9d8a146a0d2c1a51a911a7e00a846287830f040f483ba840b08142ef457b93ca265411e8a9a877f1b1440c4369891611fc63342d3892a3752168cc790922375a167c533093e4022017c631005e035c06a83df246900be730802e838f0c94150402f986600bc43887e705a2071c32380890ffe206c167884907560b4c133827b108248d41e2925085a7007401682d2859f00bc16881c70c8e206c43887e701121ffc06b80cb003a00b41f082cf0af6099419583090536099c13d8841065e1b0429983e9069a15ac0f9812d1c920da2167c093012e1a7c11983bf059d1a7e04b809523aa0d2a0e3c1c7186620920e3c02f10e21f9c47b80890ffe071c3f8871f114a1a7c09684bf108a0e6413d90f705391c7e168813522ed1a7e01788710fce160c044869f10920eac0cb821311d51a7e01788710fce160c0e380890b620f8406a80cb00560854257c1971f36063a0e3c02f11ee024c04a84af038e082447544af805e0b44096814722ee2262169c29f053a0c6c132402f85a600bc61287a1095e241c2618803114a0264049802b003a30cc900882502aa1fc404f871e895f0b4c3d084af09861a7c91a47df84f60a7a257c4af05a600bc44f82d12112106445b8bf08f430b443d08907110a12bc326913110ed1e8604b80950fbe221c3f1887908761e8430547e3805e229416982d10c8a15cc4808bf10bde3fca3efc02f05a60b4432686410fbe1fb46198d970fca307435a860b08761f8c43a47ed8fbe0b4404a918f246a20cc1e286c111cd1f7e168864d184a1f7c32080d701960cac3fc830918661fb23efc2d10c8219343ef88008ff3214442d9131109d1fb6168802f0fda220488488828fdb0b4416987e50c82193401785bb01b2035c04c802b003a025c0aa87e30cfe22743f6813519dd1f8e2f787e32262182c431841922451f9640888128fc71f8c89887e48fbf26c489887fa895f0b44483864111fd00be3ef87f9005e12bc40a884e895f1fe41d588150b7221dc16985b710be130c3fd84af0fc51fe601785b705a60b44326886710ba0eac3fc85b90fe11fe648388870986200c257c0990126027c660402f986616dc16982d10132024c017812d028e1f7c257864d104a221c48388030fe2130c04f8c0d093e33323efc815112912be0178147025a0f8461985b705a6035c06580990126025c19584af104a221c48388030fe2130c04f8cbf197a0adc1a844af85a20b4c32084af0ff21fec4008351087e484a257c5b7061212bc04b8095069a33c419691ba895f0264049881f10261f7c261809f197d00be0498095005e225440e84af038e07cc41c8d2710f120e641c82d0895f00bc44a82d1095e1fc432687e2912b0b4443388790c824aac43a486785a2191432692ab120112be169802f05a216dc40e84af107319348e688ba895f21e418484ae805f160c01744af90be21dc1f484c303e612ba40ec2d1100619343fd881581122072169cc3305a5169e1c88fd885a700ac00e85a7107205542d785a7025a205487b8839003a00ac2d3815505a6480241cc5a7025a0b442d58815112a232c325863d10ce233c044834d065e0d4441c8233073222c613d829c912b16ac2d3812d102a43dc2d582d121ae184c467843f11e9169e2d385a90b560b444468fc71161223644a856f116121c6168864b0c9a23da3f3c2d110f2191c43845a791a6205444685a70fce04d425f86311071169e2d38209118d214e04f9110903b160c68845a785a203640498097012a071c2d388150fce207448288d70c9a190443388cf0bde214c41c91eb25a24892429c4bf026a3f4c446481d8b4e2054168881d1196192c4338089226e214c7e68cb90ad620e41cc8196903b169c40a881d11a716c4463481d812602540e387e711a6207444648f58c8a219a40ec135103922de2b788b691330b44452864711311ffe16887ff11ee190447a47ff8ffe0b425fcc25b21ad12be04c8093012a32d42578d21036632aa40ec4af1946036406b8093012a194c66f83510466435c34244af8132024c04a8cb519b900be21f80d9005e422423d84ae90230b4441286470c9a190440d881122622072482c2d111ae191c46542d38126025c16948598a4e475a424c2d110b2191c42e47ff8c7a191c480457b85a2200c32387fe85a315ec47982d101b200bc23d82d101b200bc23986cf0b1a44aa2bdc2d101b200bc2bd8473229211ea38fc135192d15ee46185a911ba45541e2923485a330cc31882d0877f0c048b7923485a3025c16880d701aa02541df42d18e3e212491a83c505a23f7c32f8e6285a30eac2bd8073246a1c7c48283ef0542035c016829f0502036400e8097012a0b4413283c10bde2fe2168c093012e0b42482cfcb122248d41e28849012e02541e086c70d621ad487e86f32322241260ec3ab183316d410383f90636053a1dfc3df077d30562488cfc97db13ec835457b97da46c42bd890b120a025c04a91eb078a414a2bdcbed22fa15ea5f6c57b18322fb486b828318292fb691a80d7183a15ec60c8c1f012e02545f683c0984b025c04a87a125c1307e1488295183e183435a80d701aa025c04a83df0785307e04b8095246a0c941e283c12036241487e89109833025c04a9235078a306460f83c10d6241a448590531209)))) (q (q (q (ReplayFast.packedGroup 6 0x32f661681f1193a14140f48c83011a07240718beb01e632fc65e477b99821dea666ce9319051dee0708c8d17d632441f182dd01e62124643877b056a0adc84b8c8a99830a2464743138d160c4a651c08d0392328c76c4cbda3ca32f464a4cbf81c6033c06d82e505d60b7c6458c91191a422c0f68289031932f60468c071db215540208cb599363eb46494caf9cee221e3e5800721c51e0e038802f01ce408417d82f119163224646808f043a1e0c07a90b3110e128c64c490189e2326425180f70a3d0de607b8e70862308b46458225190e00b401383790c5a0c444808c9486f308b46458225190e00d40168027195232542af8557193a326c2888f6f06f23b440854cab8c5a32a6287847a994b07b40b44ca3807e310263cc1ff18e70f1c1f241898aae056c64d81cd03123212634c1091e39319e27983ff098d19fe17e850f0cfd319614588d3191930b61468c8e98531a3c3f24c0588fa127423a840519251ede1ff90c08f0700bc30d8619192a3cb4650474185ea322c04782ef191a0bf4650806505ae039407080fd09f21a3439687250f061d2433a86530dde325c64e85d50b22168c641901f033d09d60ec806506c61d043938eb10eca004c13a4741801a003c3a0477f8d1a3ba2315cc8106fa3242188c08f0c5a32540348c9f01d2034c06780d1019618ac5f58105187a32646428c8d09ea1a3c16c82b71ce60c443bf87af18521fec64d462b8c5a325464f80e9007e124403b870b0e2618ac3be8c8d05b20adc188868f193118ae64c862b09ea13e464a862d194118ae0848c85193203a40678e9d1d1e00fc30a808f0f6e3254245901d0fa223dc00a87110eb2301406182e305ca324465086250c5630b4640855f02b632741af8eef07c207fa616c37d02d2048c9344c0580c63a6c3e58c810396073c6418c9106fa402a3dbcc9901a600fc64f84a311ee1854119870b0e261c5474887b70f5e3194644862d1942327c25186890c9e30b46028fad1935319610d82e104dd315e740807686f3326463280e9020e2fac64c8109190a315c644808f01a603446348c9518ce0a0474d82e319220de41bf8ff898d30424642810717d607340478063193203a424587d30abe3e5464e870b0e2a3acc3e587af02f60b946488ca11e063d7a633c03501a611ea632c4f309ea325c95c8c9498af023c0e682e11f0e3a6c753835f09ee13e46478c91193a3284629c3eb1ddd313e16c82b7055131362af8906981b076c0e88c81190a05c46068bea98933a3c1b78dfd1be6325430a8467188f124464f4c4589ee381a620cc8f050a321a43bc877190d30fe3d487a50e7e49ea61ec06b020e039a42ec1cf05ba1f2a0bdc08f05c61c9a040c081010a30f40b9c173191d05de05e80c509ea13cc27b84f9192a325c64e8ca101324ae494f885d191902160bd8c8e810332640bb806d09ea13cc27c8c95192e328404c840d2572386c04286d30c5a02046f34c3d832e0dcc6448beb06be02f42788c9b032e0ddc1b683711922326427a84a1192a01f47fc870b0c2a3a4496a408589e2026427a84f709f2325464e8ca1081a11cc0428f6e9873323c1b98c88986f3bdc80c4c35991e0dcc6404c29839a05e46404c278912327a612c1791935307e2328c1d8c36327a606c8cf191a03f401f80770e163a3c4228ca10a22142c64e8c971b82157c2a98c8102ea326a4d8c105205e2fac467803f11ed24ee01f85a0920f05a4640490589f23282480cf6f23a523fe009826c91ef03dc03b4185830a323a47acc8d11d70a5464748d781fa1a3c28f48d38f1e327a467c48b090e2fac0c38c9a91970dcc64748c78a124b9a1b7c36f191d22ee04790e6916f187c2818ead0eca1194452c01706c1227e64d818b8316323a44ec0fd05d2122c70a4899805e327a44ac5a31c61221e05d86190ec21dac3c188870ca621d464b48879eb6221627c8c9891071a2c30c88791103023c0468c8b076e320a43cc2db00ce39dc7398217043a0ad48fd8c8a90ef0a4c64748758c3203140e48c990f1e32540388507081a38c443b8c9110ea408464587610ed61ebc78884d909a121de0ee81d5193a168c641487599320c04345826710ea320c0e581d3190a32040828173053d21d630c80c5076e322c3b088410ed5219e001800f1f1521760f2850d00e2327c017885d10ce039a438c09109e601e2433c1e50a1a08442e9485d993e18b464482db0c2a0be4645808f043a1d8473b876b0f5e217464c886389e6217e70d8c9690bb11f464c868f09e6148464b885b89b2458a428c07d17d5213e77d8c808f1f185c244868d01fa13d4427878f08c9213e34680fd091213d442787a90a3d213e00b80090d1a0b7c07e884f06220ad430b84891d661d9403b826f17d632241438c87056e2ff4645484f89121a3407e84f510821dfa422cc8d05be03f42458e1519122114424c285191d2116646848b0d1a13d407e8c87007e1e82420c7af0a3d20e6647817702f62fac2478c9a906713d464c4825904a05cc64248258396402c641481f86c2325240ec177191d206e6528cd6903319f415041f981e607e2409c13512752046567893f026a27f2401ccf319f120064008cff09be3262400c4e109b6325a3ffc0f71e6a1f923fdc4f5090e147a3fcc0eb1d911fc602a81548fdb136c3f286530f4e1e7426347e780ba) (ReplayFast.packedGroup 6 0x30c60ed81d119022bce0b98c84920f074462249018c320ba4137876b0f5e2402475c031017e241c30a88eb04ee3222475c8eb058e085c01680bf05d22bcc04780911916325c17682270a0e321c61e8beb04de3a443858eda95e70ba427c82c7042e39da475c02d004e076c0e681d9193a3214648850d1f41239630a862d0fa2325244fc283190d226627c82eb0e4d217e3cc8c9308fa0b1c40e8c9500d213d43fd83fd215e1a1c34684650aa6328430a8c9d18623d7c6458c91011e073c1f18e86903b11f41638c9f0d1e216c290473b858e325c400868389e6146223ac50f017e0bcc44c8c3c861f0b6c0c28c8501f2143c0e6806709560c3c30a84751fde3d641fd8405192e3274649904919e61e1439b8c9e861f0b6c07c821904de1d8c73d8705061e327427b909d0122217a187c50f1c36372c2398c9719260fec8608c9e85570b941554275811e0adc739426b993e3d342068c97080a324c1fd8c9909de20042798c99092a0b1c28c87a90f121cdc6438291191a1a3c34e8af28317207464040bf861e322464c82c704d62fac0c28c85017e32740f781f103d63204648901f06c6062a05fcc9904d62fac0c28c8509ee0b1c1878c8900ce072405f8c8103da079c6488c8305ce023466440bf993213dc1358beb017e11f43418c9501c61cec0f48c911f1e09d239dc26b17d60c3c644873b05b623d239dcc83193213dc1358beb058e301c2aa889e84d702fc64c8683192a038c2508497196902fe64c82c7017e13dc64e826b19ae2faa188c4ab1c3509ae1878c89193202fc27b8c9d03e232440f78c8106c6079464281eb203e0b1c0c5c8eb0e7502fe64c82c7061e32240e4826b11ca2fac05f8311192207b40f481f11902407c64e818b19361554751815d05d21d143dc8e650aed062e472818b17d50c4664c82c704d623945f580bf062232141878c8900ce07241738cc981921d640ff88eb87c623d213ac30f1912326416380bf03920b9c78c40bf99320b1c3418c95061e32240718091011a02fc64b8c83081a079c0f481eb1902324464e82750aaa11cc2558c9a91cb3264163830f191223940468003001a320c0f381e9190232446b08f9891cb0c446428c99058e09ac1878c89039201e417382db00fa1c443ac83e503fd1dee3d7851886233264163826b061e32240e4818503be078c5f58c83192202341738078858f03dc07d831084d718543418c9504d62fac47284a9193e324c3bd8683192a4ae464c830f1912019c0e480e1192e20041ff85190f521e943c487cb21820b8416d8c871916323411382c7056523963418c9501c611e2135c6150d0632540e480e304d6239423a8fef080a325c649809111d509ae1878c8905ce09ac6488cef19f1239630a8cff1936327c4728003199133fe3418c950392129c64980411ce21dee048877a91d701047384683861e32244758c8103da32441738c9903c2321407d868317d6122c27a86fb0c3e328464c88eb1902078464280fb03ce320c04681c9061e322403381ed19220b9c0f78c9d0d062fac2458c450d0e038c0708cfe8d0723ac640868302f23442690c47f1ed9344664c88eb190207840f78c9d1936177c243855316111a0e64c84f511d632040f38c83011a07241878c8900ce078464280fb03da324417387271d5a07bc64e80e301c211f462286871a42326c2a984671f6618543418ca091d7326427a830f191207246888c8501f623ac2af8c9d03e207ac6488c83203e0b9c1b1808d1d3d348623e84ad193e3cc464948eb9932344464280fb09ea0c3c64480670392348464881e91906023469f88eb0e4e3ab4613846691d70c3c64482db191a32646888c8509ea03ec3e988ea9a7f0c3c60e8c889a4332646888c8509ea03ec1878c8905ce307413a4d11993213d41878c89030a077c0f281e317d6320c64e8c9101ee157c6f748eb91d62faa67fc6150d0533f623c8c9499df3a0c03e48e5861e322466b8c9d094a01f43858eb31d3a40b464881ed03d232046418555203e2392664c30f1912019c0e48e99011a320c0f381e91991335e1878c89039207bc0f88c81199b3a9c6484cc9909e3242651cf7709ad1dee95c8c968b83128c677430f997e0c3c1b9c0f901ea0c46642818517d50c3e0708c8f051a0a145f58c8719fa1c4c3be831119220c3c64081e1190a34fc3bc8c8b056a425a187cc8f051a0c4464882dd17d633f4389877d19ae3274759806306e60a146438cff0e8e3a74651877b194232140ef85c1203e0c3c68082b7192a37f4645431199fe3a741b981c903da07a46648c81203e3254651815d19420c4479d45c1839207840ef81e3199a3204641901f19220f1c0ae808d033e17043934cc9839207b40f481f11902407c6648c9c99ff1c2c67e8cde86270b7c1894cfd993e32fc07180f51f5601f464984a50922337664d8fad19290dce4248c8706e632fa666c1e103be33321b9cc2d17d600fc1af80f500ea1c2c74e8cf9191e0dcc6408ef319b933e60f681e9199b33346404cef89ee39c2670c7450f32119a66bc1f103ca335a65ec55f08cd328e65181e3197a321266fcc2d17d5328e6168ca3011a337664181df19af1dec6424ca397d63244175877b190a077c0f28c83193a141466b803f190e0a0c65180f51919335e0f28c9d0a0a0bac03281c91d3203d465fccc11919)) (q (ReplayFast.packedGroup 6 0x143464e8125190213c40ed8c99058e043418a8507192e024474f420b806611cc23e820b1c461c4423a8beb0e7632243a18c8d06e601f23b5c4f90fb11d0e41288850fb11cee23a8beb0416388c38887431cf611f418a88410ed6323405e882488eb082c3a287af08fa061425484ab190a32646498c9b0e76217c646882508ea24123b5c47d062a1dac03b484190aa1dae003826c841711f40928c81006602fc4528c91116e02ec06281cd03a632146418185024e04a45f5820b191211ec3b58f91205e18963128ca08ed720946468315006611ec30a8f9104e632843b5868d1081082e17d820a916f0494640810d02b522960928c81021a07640ad487990ce1e4a412c1251902043441282f305de0bc41768ca1191232446458c9f0c3234ec73d87431f3120960928c81062a0434012802b017e039c61e80e9021232645f58c85039a056c74f8e2300061c4403b87698946327a105c02b004a02fc0738125190200cc0ed81cd03a632746428c830416049c3b4481f998232223ecc7d919411dbe3778ca08ed3189c23d47638a1a141c64e8593192d18be3a58765043a13fe1b1826c824b00cc3b78ca1024a32a427f876f19420bf464482f91916087418a862f183a09ba317c4ff0ede328417e8c8900ce048464182f3191a0dcc31780e5011a0c5408680330ec61d943a48cef0e4d049627f876f19420bf464482f9191608741798c8d06e60bfc64880e50242320c0928123062a18547c88c9519f21da4137476f89fe1dbc64682ed05de322c64488250ec6207c30a8760903f20943b184ff0ede32341778c8905da322c10e881f09fe0394019847a904b048464184ff0ede32341768c8b05de322410e862f01ca0c5408680331cde1d24156819f0ca6335a3b7c76f192a209464484ff01ca00cc13c847a8edf2094644876f17d6018c0908c8309fe0bec64883730c5e023418a85030e561df443c83e315e521e61b98313193d1dbe27f882519120bec17a8c8b1922061464283e306e61dbc1438c8690ef0dcc30f8c2310ed21d603e847d08e52096442806706e618bc0908c83011a0c54395877d104a324443a8beb030a3214754868b193d21d631780670242320c04683150e4e13fc072803310ea325441c88b690eb11ec239861508fa01e2412c3730f07220c64f462f89fe0394068812119060c54012802b017603140eb81cb03aa32746428c911ede061417d8ca117d632243178c95188e3852317c0bf0c4b1e0c64f44ff8066009401580bf0c4a322441280e701d2332465084ff192e229464a8cff190a31a4646862f08e611f443a8c9e8c5f00ac01280bf104a039c67f8c85205e33246508c69191a1a3427c80e90c5e32443128c890242320c0468d3f10f133fe6648ca1110a33fa69fc8a5192a13fc688cd11192d33fe0908c83039633fa688c615257133fe3128c8900ce0484641808d062a00ac01280bf104a039c07480c91d2a13fc64b810d0066328a452ccc9194200ac01280bf104a039c07486251912048464183150c3e140c4528c85039633fa452c0e9030a40bc3cbc8cf1c2a2faa27fccc9194213fc0158025017e209407380e90c4a32240908c83062a0434452879719393326412862f19220494091803324ea18547c88c951a22332464b4d118056009405f882501ce03a43128c890242320c18a84fb19fe072c6428185205e233c37d8bea99ff20e495948a580ce02344524c2586e2323a412ccb5104922960eb80c91d2a3f72412c62f1922229464783711049229627886251912019c0908c83011a0c54064872b0e4e3a5473d8ead19fe32846888507192a326430f88a509e211943e88487184a2faa688c1211906023418a84f10c4a322403380c91d2a33fc65087271d5a043464b8fdd193a143464a861f080620e42324cff821a144428588e099f3075418a810d006622ec677c19f09f6335e2c884d7192d332626b85ad09a132a66548c94995713dc64c493b9e8e11a2380c619193d18be09083c502460ef2312c8cb024a048c01882810c4a3254313c6270c5e1ae2312c125024600c4140862519420484641831508aa32ac6168beb196a1c040eb8c9d0a12325c64c893b108932d61638c988e0318946168beb1942140c30a808d0e0132ae092812300620a043128ca119562fac6328c98995700ac01280bf01ce03a4092812300620a043128ca10a0618540908c83011a0c546558701988e1c02655c02b004a02fc07381d703963274642902f207e211249dcc9505020a0c30a9205190e2fac49d8c9e8fb300cc6554315862a1f6465082df197d238664e8fdd192d058666b81608fb30c5416b810d00621f6428785110a16326464a8c9d192e32d4140835f184e3324640855f11c2335e7128dc0999300c418a82d7196a0a04090837d216132d63ec850f192a142c64b84030a22327464c8315018e0434019801f004a00ac30a8c9f091211943c8874924623f74312812919051f6601582d7004a0c54019801f24621f6434286258c4a4a2a3ecc033062a0b5c08680bf024a14dc0948c8109ae320c64b86850c2a18b464a87d9183f175464e431585ae00940158031017e322417482db05c232846468c8b183e0acc18a8680983f32241748ca10a16325c2878c950806144464e8c9905c2322c1738c91018e04341db8c831fba1d2c7568c27183d) (ReplayFast.packedGroup 6 0x11ec2028c930082103464b828d193612843ff82ef8d1e327a146cdcb0ed2324c95c8041192e327c6608c8d0d1e1ffa105c025017e155c640837d02d1005e7488e8f06c2005c807419f86e63c820c4cc8103b2213a0acc4910f2a1e6471187151a02001403d4129817e01bc389877d0e16018c01780e71dfe0bf417d8c8d194232441b98fb1079a0c4a093c1d1209104961f181fe80f33a9c644402580f232544198c99196a049c1778c8900f232540928c81062a009464281cd0415009603c8c9505de3224467802b004a04a4650828d193a4a7c646818517d630746b14129993201e464a82ef1912187c65a8127024a320418a8129039a32140c28796824f32d403c8c95024a32042ab8c9b05de32241468c9d024e320c086819f039a056464281850bb611a45f582951942325c30f840319321f443ca8e230312323a0cfc2ef1912067c6488079192a30741778c89024e320c18a88bb0e85067e03c8c95024a32041778c8906c60bdc650819f183a0c54177879319110bde17b82ef191201e464a83150c3e1e4c1468c9d024e320c012802b017e024464b85090b464b2217bc28d193a049c64180bf01ca0bdc0488c9708eb168c2ea42f785de32240928c8100ca0c54393876505ee328417c8e7519150bde03c8c95062a187c13942ef88ea0bd4645808f062a0bbc6468373024a320403282fb192207643e5875305ee32141f181d903fd0bde23a82f51916023c18a82ef191a0dcc0928c8100ca0bec64881d90e5a1e8c17e8ca101ca0a3464e8127190601e464a82f70aae326c2ed82951c26325c2c88e2885ef11d41778c8d06e6049464082fb1922076417a8c8b011e0bda23ac28d193a049c6418025005602fc23a8ca10a22039c0d3914688eb326423a8beb00f23254660884488eb01e46328c9488d3144476842958a124bf2146c29519120a341b98cbe851b049c641828d076e322c04781251902076c03c8c950abe0bde18a810d1d450a3665a8c9100f23254086812519020a340ed855f062a3ac40cf876e851b0a5464481251902076c03c8c950abe0c541af8cc1191a323c1b9828d050a0bdc5f58c87007e01dc38a873b1ce21e6430a90d285ef0a3464f849117d50a5665a8294833f049c64180330122067c64b4295824a32040ed8079192a157c18a820b983a04a20cfc50b034e135a094cfb51f0211a2093c079192a04946408065062a02340e981271912082c646829506e618540948c9d0abe14043968799127504a603c8c95106600ac1058c8d0252009405f837305ee039c0928c8103a602340328315021a1c943a4819f07d716448a3420b841632840938c89024a32040e9808d00f2325418a810d196a326427a8c8f23ca3a7c64e835f06c6314c64842f7841632840928c8103a6023403c8c9500ca0c54278850b0a221cb464b8c9d19321e641f54295841632840928c8103a6023403c8c9500ca0c54646837305ee1cb43cc82950a16144464b8c9d19320fae201855f184e118a14ac0bf0416328464681290056009414a42f7991a04a41058ca1004a00ac05f84f1052b428c073412986e6082c65081271912049464081d300f2325418a810d017e039417f82f91922322c1b1862f0252067c2808591183d082e65a8079192a140c0938c89024a32040e9808d00ca0c543958e7b0416323443b8361110e2faa105c1251902049c6448c8f00f2325428181d3062a0234032872b1cf6187c14790ad190d049e65a8199024e082c0928c8103a6023403c8c95062a0a546508c8f051a327c5f586171dc10a5604681251902074c18a80650332049c10580c91c46043401882fd05020d7c0ad420b80f232540928025005600c405f84f10a0614046508c9d05fa0a040738343025614dc8a34127824e327a094c125190202340e9810d062a3a7a093c079192a20cc65a8615024a32040e9808d00f2325418a8c8f051a3b845f54079824a3204032876b08ea01e464481271906074c18a808d196a1c943a4810d0066007c012802b017e48c43138537033e1d8c71885d511c1049e09381290c4d01e614a8beb08ea18541058125190200cc1b18079192202ec0ed81d3193a320c28683b719161d84748870b10e901e60928c8104160d8c648831508ea18543b582f706be02fc6478079191a0fac1ef4079852a2fac3b584750c2a0c5401983730c46143c239847d10ce01e2311c3730ed60494640820b06c632443c18ca085ef0bc417b8c8d19160dcc45d4295841604946408855108211d43b581251902061464281cd19320b1c30a8c8f052a0a4c6468c87193e308c441808d1942320c31486231c7d1dae3b58beb04160494640882510ab32441b18841985a3222412c76b17d613c4012802b017e209407382ff110a3282412c08704d6326427b8c9c8ed71dac05e84f1006621d23b5c07309e2082c1af8125190200943858e91193213e427b8177194232743b58c8906c620946488c8f18a6042a412c4750c2a082c0928c81004a02fc1b18761192240846454475806611d423d47d980820b1c3ff851b192e136484d4743876e322a39dc3151be6322c0478e7088eb04946408315021a13c42868507193a325c64c81db01220b1c7518c99058e0494640806509e2143464e81db062a141c64b80910f961c2c019855508ee326c25384ab19263b9c5f5420b8416))) (q (q (ReplayFast.packedGroup 6 0x3045f5801701d203340658025191e0dac1ba80d7190e00fc3b48e7081af089461b40bf8102320464881d9002e03a40608ea717d50216250807c8103009405f81691872021464a8c1d01ae323416d80c117d6021464a8025017e05a4040801701d220e437d40d7804a02fc0b480d7184a324206bc085192a009405f816901020d7c06b8c89183a005c07480c117d60b9c0848c85039e3264245887881af009405f88cb02d102160428c991936009405f816901020d7c00b80e901a603045f584a101ae32340848c85032e0a241b8837706da32246488ff905ce073c30a887881af030400b830102e6042a00bc161192a062c00b850d1862327200bc161192a03045f5818b002e32040ec8c91031202fc0e98c83012a01c40ed8c9d1ede189200bcc990312058464a8071002e035c64482db01822fac01280bf02d20d7c0cf870b1d2239d413682731916001c30a809725723ce40738c9719260be41358ca0833f32640b08c9501822fac00b837325e601f4649847d1e89062e64c818902c2325400b80d719120b6c0608beb06e6062c6498041092e39c443380911a21062e10e8c8b012e06240b08c9500e2005c06b8c8905b603045f5837300c602fc202818b0e4e024464b850701ce0be4650819f0c2a219c133c47d1c35067e06b8c890e02226a0c5c161192a067c239819f02c232542838c97012211dc30a818a843b32640c48161192a005c06b8c8905b603045f5837300c6023c10e88bb20a21c9c30a87751d664bcc6498405033e3fbc8528c971942194c156419f81822fac00b847d033d062e0c4801701ae322416d80c117d60dcc0318cae831332646558c9d002e035c64482db06e603045f5818b031232440b08c9500e213e42798ca1192e02647b7418b804a02fc040816882c3326400b80d719120b6c0608beb06e6122c27a8c1d0df504a62ce81a881af005c18080c117d6058417e8ca11932035c4228c9481af035c0b0801719320bd464582d706e603045f58c9f0946099c13c8c871fde04a206bc16105fa328400b8c990d1a13e417a8c8b011e0bec64882d701ae01bc1b980c117d6009405f847d04ce321c11288d3192a327c0c58c9d051a185413f8169190207643a0418b81822fac031802503ba17043e580390f4a062a133c03f056e086c77880768253089400b80c117d6058417a8c8b05fa328416b80e501ae01bc0128c970ca604a47d58c9300be00dc2028c950922185c13c8b2e82c332640378017060203045f580bf193e00bc25180e704ee0c5464a878f1942099c288850b0502327464b835f062630d42af81611b8200143cc871504e109de0608beb193e005c1b98025017e0c3c64a862d0a1a141c6508c9d192e09ec13b816905d20bda187c61501822fac251801706e61e3c650850b061d0ba60ed8c80858f010424b87fe802f005c6464271891623da00bc017193d09ae24b88010ffe0ffc47b86610e161e6c2634017903e005c01780bf0c32186c6508c9502b30bcc795401781822fac135806d00de01c46408cb519123254248815904e2210c1b18c91191e0a3c6438219007e01dc3858e8f1d22005c1378ca1018e314c65e8c9c84e309ac0608beb00e23254248806f191232d41af8271190e0a3c647415981822fac1358071192a12440378c8900da32d4608815906be1b4c1c4828f190e09c6138803f18ad0566647826b058e01c4037863501822fac64a849100da32046298c9d0a02056465e42c781822fac0378c8900da32d464882e7031109ae1be8ca1005e03045f580bf04d60b1c64486350a6e1c8c0738c8b196a0bc4047876119221d94748870b00fa03045f5849d094a324c64d8dcb110a40b464e42c784d60df4650802f017e3bfc23d8c9519320b1c174889e88f713c40128471193211ec01c8e1f04fa23aa23dc0c117d632642518689058e1e82135c26b103d0ba60608beb092200fc2788025017e168403b8c970e1614247478c9d08ce32f461a8c4c84d70df465080c117d602fc17485370e46322c65a87611d221c2c1358c950a0611ea135c0c117d63014135453785d203045f584f1196a11ec64a850d0a0e326464e8c970d12128c438890103ae077410e8c830e86324223dc4910df50df601780c117d602fc1798c9901ce0b1c251850f0a163254187cc971dd61e6438a826b818221420c5c037080a10346498c97092a1f920c2c2df0e4d030647a8c991082062c16d8373193e061464281cd0182325427a848925a503060c28c85039a0b6c0338c9f0d1e0dcc060826b193612ac431872b0efa3aa46488c8f11060a4c650830f190d09ae0608185190a073416d8067193e1a3c1b9802f00d6127c6228c9d04d6021c1be84f909e6328464b8f6f103a324495f87ac86fb0b6c03386da81830b6c64f80910182003c64b840d0a0e0df464d849f11ae1ea43b28f3704dd0df60488311192d0d8628582f3187909d627a847f1e5d099e1808ca10a16325c2888c9d184e100c0488069058e13c41338225045a321c64582d9181a09d439587270d1e1dd4756901108c6119432a855d0c410c56646868f06e6143c2838ca1192e0c54112822d190e3abc64543158a0e325c2868c9d0a1e32841b9802505020c4c66f82f789460bda189c1db03ba18aa17bc06301220b7c278877f1ce233cc01c84051c3d0a36660850d191a) (ReplayFast.packedGroup 6 0xbe47df44d58cee11bc8cc422d8d5a1ad4116447b8ade38da234c63d165d0dde1bb8a3e86530ca434e43f18d9e435c14290b486fb12dc79c84b484fb16346bd423184fa08c21bbc37d14aa0ec41bb837d0dca29521bbca2f06ee0df452a83b11c190dde505837d14aa0fc41bb8a530d9e19ec5268f590cce190c22e8dde885f144434044158d9e17bc86b9227243d0fc61f885b10b6a16cc5118923142e10544fd821307560fe4180831b131a0db48048233083210943098a46882b16a451b841522aa28ba20ac37714a60f14896906714aa48848f88a4c87e328bc1f8821313f616c42d48a23146e170c8aa9033078a44b40cc90b087e30ddc5298f9d0b66282c28a8a1686ef0fb452a837714162d9c7e643ed8b1635ea1c2cf4321110dde1bb85b11446449c52a437786ee46b42c38e0d0d3a28bc36885df13d616a41f88a37222e27ea1becfcd145e15bc2d88a2286ef16fc5178fe10d2d0dd618d916086e70dac6f983ba86e30dc45f3866d17d10dc6331866717c90dbe1c88d45029239521b6c09f05890dae17d828086cf07a41ef42f586aa1ac4373420f841e0bd21adc4f50a350c56023842b0f1a028a189d2fb0c050c3e211854685ef19b44e840bf817e18ca0d1c1a3228d0bd619183f885df13d43e942e98d6a0d0c1a08cea85c310ec30942b780e249b2156cf8d08e500c6018803524be3f44227429b80ba3d8214ac101016503162d684d709dd02f62ba87b10f6a3a3c3ab8463018a02f40fd428d8bfe01ec865842e84ff126c13bcd671d6a481a139d2bb1cfe3cfa138c4fd205109b60488bec837f0cdc6cd81be84d7046c0d441df8236077c0d4405580aa02ba116cf8d08ed005e00b8ce9045a192c3228bda845b33a45f185f919d248ca112c3210c1d087620a84d484174aa412583212106495a0fcc58d0da21ba20cfc5ef0cdd062e19b839102920d620c2c103053d05de1088f9c82e70264284903c82c31ccc09c40d786ce155472240cd8ade4592061c1f10ba5030693b86f0817f1ad43568384810b13dc0ee87ca810303e40c2407983663a9201cc10f06c63082012c0fb1f05005e6218fa318da2ce2007c00f1912330406080250071003e647800f05c2322c1738c91002e0b6c0408c8101822fac0128c85018603a403c8c87007e3b6c3888759076e320c63c8ef280f3003c16d828f1919009600780170212323416e8c9105b2322c16f8ca105b632240638081190203045f58025192a01e43858c490416157c64d8469193901e600b8109191a009464a800f05b632244d88c40804b003c16e8c9105b2322c16f8ca105b632241b78dfc801f005c066800f004a05dc81740258182009401cc10b002d009601c800f018a0204640801701d203045f588851932328427b8025193a32246478c53199900e600780c50102320400b80e901822fac1af80391d0a322201ccc99004b20cc64a80c117d613dc27c8c9d194218b4146401186720d6a007c03901ae1c2c3b680811902074c641800f004a32244408011191a0edc6458c410436313a01cc00f004a32244408011191a0204640801701d203045f580631d3200e40028041007e3a7c6498c8706be0582012c0c117d600946438219002e03a400780850e163a44136876d00f232346278c8b04de02046408881076e431c0e98c82804b003c0408c81002e03a40608beb00c600941f080850e161c4405f8759190a07340fc87cb011a06da042c01701d203045f5807501ae000c04240bf87da323a012c079191a003c0408c81002e03045f58881010a074c0ed81cd19063274642902f01ae1c2c38a8e910f5e009464a889d19423bbc1af8e750e85009600b808119020734642902f03b632740e98c8301a6033406580c117d6009405f817319260bbc3ec417380be101401b821704de185479c40bf802e020464081cd190a40bc0ed8c9d01822fac24b84a1017e324a06bc017010232040e68c85205e076c64e80e901822fac773807d1926233c2508c95017f372c64d408580f232340408c81002e03a406980c117d6018c3e587271d323c243858765000e01f4137847d08ba185467e4079801e2204008c0811902005c0848c85039a326407480d301822fac03187cb1d321c2c020807d010a324c2458cdc801f0204640801701d203045f58c9103b201e465f801701d203045f58081190232440ec8079017e02046408c9103b203045f58063002e03a400787cb0e16004464980d7007200fc6438161844a005c06880cd019603045f580250502185401b927d080a325c64a8ee5193d035e0408c81192207640608beb00c6005c074800f1d3100460608beb0082035a007cc9101023204001800f0022321c06b870b1d2213fc4248c8881af005c07480c100ea2faa008c301018208cc14d8017192202fc06b8c85205e023c6458df301822fac008800d010232040ec801701d23b6c0b9870b0e263a3c3be88e519420f2480640d781822fac0408c8103b2005c07483e30e1d02fe0408c811922076400b80e9019a03045f5802506be02fc64480d7011e02440068c8b192e08b40b08c9322ba05cc64341898bb60a520b9c15b1d063b6a0b0c0d7001a000c1af80811902076400b80e901822fac64c849720ae01da06bc0811902076400b80e901822fac03187cb0e16326406b92f31925035e0408c8103b2)) (q (ReplayFast.packedGroup 6 0x466c2c48089032e065414e81430276059444388cb006e3b049438633044e0bfc2378f7301ce068c2ef48f5872a02243ef831704f623d21c8cbcd072219045e4892312f30f441c9918c924719045e4839915be09ec369919b067e46341c483c5005e02240b1829d048e33c44e648f58da618cc47a9286921b4a1c7c6929a91eb11bc340418b84b2062a1c8cb1d0c9a2f32126c885255908be19b822f072209341aa40719cce23d403880d7121a1cec3238923234626a2491ce6700e2191c59180d71cce0c6c47a8071121a1cec1978647124624ee2d88b0292471cec32390ef12960eac106490d8c8e2c444318903a2124bb2038cfcd00e217b62d88b1c87a70f4c452430f87564192132c339073e094a06bc30f0bda417448182650e760cbc32383c90d821b7c06b8b1092072ad450383c9065e1b0429980d7161517b62f68ab504ca399a2f6c30f1206399c32385ed120b16c459145ed8bda4bb2481c3c9165620bc67889a480e301c457e490187ca0c048e5914091ff2c542e18b08861f0c3c53545ed8bda3f32187c30f1ccd23e63318b368acb198c2b248f5861e29aa475cb03155e3aec4d048e59412468c4d348e19dda2962469c0d11c15229e818884e86470c8c4534097820602ca00dc01b012d212600d884886df006c1b744138036104a2cec01b0b39091e00d8246827f006c09f471d80361c72467c01b1e25089600d822485d3006c1744173803605ca018c01b0061232e00d8b72837f006c0df48bf803630da45dc01b246d22de00d92708643006c19048a780363c52452c01b2485102e00d840a913f006c94f420b8036082a44ec01b24f90f4e00d83d29117006c93348878036498a442c01b2385220e00d92309103006c7e8487d8036420a43cc01b21151c8e00d872290ef006c81f487380364082438c01b1f41219e00d8fae9097006c7b748478036385a126c01b0499039e00d80e6806f006c01b4531803614c2417c339074a094a413c3370559203e8848b0a900f08f418945ed8ade2c422b2d28f0d250c3e538864714e5099655d86471579037e8848b0c80e315bc585406f8ad62fc2036cb050bda2cb2035c13d0053482c00dc02900360eb400d882f01bd009e1fe842a8037203c43880290636201c1d5806f00d60a7400d825b104e08cc18082bf0546009c096834f065e4004423402780520eac42580de8037203c4388029064a243418d83ab00de01ac14e823300e2006c01388f904ca15942b5806d10fa219c43988a70a4a150c0968f5706ae3044481406d80520eac036806b10ee0634096814d061e229a43bc0290426037a2b2c565101f3f1401483ab101e037a43ac3a120c121c6014806f00d64372425c02900da01ac109818c905f162c407c02900da01ac109819481b713d4231402981b60e6406d8871101e21c4014882f10ea21c4014882f23da212a407c3a5101d21d68c28cfa815702ac16a48738b1a22fa435c0bb00ed219e2c1814d10cd21960a2927e81b701ac06d80df0b1201c425a486183a207ea1efc86b1a1103767e2819481b7036c06e83df00da01bc1c183c503e60f9c42543dfa29a01b403590f3032a0f7c86c857f01bd0f7e2b58fc881bb0f7c014882f00da01ac0c9886101b6453436080dd0dbd2186096814d097e203a1efc02901b64534600882e81bb03742b9857111150376432856f10c1036e85f887701ba036c1ef884b00e201bc014882f079221d437286cf25ae21ca43bce0d01bd21d6037806d25d1212e425887180e2037c2c48e42902f0ee435c420f8756083a1b4c36918f6205c6ec486780d601b40c948638742390242fc9c10ae2268a1b4ccd306d231c2348c79f0d211f3e26e87ce90ab1a243478d8290a316cc60b484f97be2f848a78be89093025487d47a18f4228d2422c58f237e36da421c4050952034c23942d389060b4a420cdd31bb611fc6f1483981fa03ec697483399c20572412c50308cd188627c8620903f13cc26e85191d8a0292209c13f0a9d0dbe04c836f0826366a40ec1e30429206627c8f0087df04241f7832a8fff13b46fd47fb9bf22f623ecc0770c5e00f400747d38a1613423e8c0fd092a30a204bc0971bc11e8e2aa8586824f13cc07d81271d191e862e18a288f3f136c32b47978ae6268a3c7c5710ae626d23c6cdbd21f235723c1cde50d1635f203ac03d01e601d23b7c4850edd1dfe04782d90e4d1dbe7b6804125f11dae35886b50c651da64a7896f12d2345c4c147658a161d3a3b1c4391f9d1d861a18f1a8e8700cc011815484ab005c6db4247848e095401b47419c6a1f9a39dd15724751c7635a834319d51c3e17382e31a951c068a989788df7048c652414b8a2a2d3a09fc13f029600da076c1cb01d91ba60e590c484ff010413f46e781f61fea1b4c48906d11b6e04792dc8cff03d403e460f8d66183a337c1d50e39195627d8c08873b136c63341f9873a07e2329c4f51a411826316867e86c302641b0422b84561822317c03b1a3918ae28590468c4b154c7a04623835a362a0efc1bb03bd188607c8d3c8c3f0d0c935460f8a6a4a12301d0e924f1170640c829e8b4304046fd4269820209a22cec05b1ca103b6076879e8b0f074c966455d89fa136c5ff91a11dbd14de39f876511fe3e6227fc2b9259d070e244851e825307ac08d81c30251135e2d18e1885f3) (q (ReplayFast.packedGroup 6 0x205406e8113017e088c21b929d0c82193410f4223817e044c06e86410c9a422410fc5b1163d037608980bf102a03720c5c0890b0612da06ec0dd0316191448281128317037414c8bab239a2cc20b1d1091459044e0b180dd017e0a64089821f0c82062c510421f83162892089c0bf031602fc0b1829902261904326821f145a15bc29283d71479087e504818b8316087a089c0bf01ba058c14c83890c8a0e1408980dd017e058c20c8441043e11ec518421f805e096c10f4113817e03740b18225146215bc0b1837701ba28c42928299223202fc1c486bb06be044c2d98a4082270ddc2f48821104628642a186ab0cb2150402582230226106c19a4225805e096c0c585a7027a08921c2c02f070a28321c4c02f149e0e1612d818b043f169c306813d0641058e1c2821f0c9a190405f802f05321aec5c48aff07320e248f992e104161c743568163070e0f6e1e288e687130e1410f86410532193457f83991712198c06e867b017e26ec5bd846b0b122b2c1848d7701120e64017820b02c6065494883db1c110e1610f82990d760e141c48fc10c820e6404485891f9e10648269179025a258c1048196886b15bc5ce4389843e0a6435d8fc10c822e721c2c6410d7619347e08b0c85d31b4c13d90b50bde0ba494d421f81ba0a6410f838517162e3c2d98b43244616a45ba438581ba0e147e6856f175e16cc5a592230b522e5a1c2c0dd0d763f045d5421f81ba087a14cc0dd017e00bc369827b244a42d47cf91430a1e039c17986d304f642d42f7802f07320d0c14c8383827e0ba6202860a82cf0cfc803413f8496097401b412b8bde111c2b340dd817e03740958ecf0d3a00bc17488f5064e082c36990d709aa09ec147816701cd04ae06e85b1017e0374607812b0d2e0e1434e828f05220a0c1808ecf0b66097409f8e610d0a038c1c483830c150e2605f802f0d5a0d0c190416782ce0e221c2c69d017e037409585b3027e39841808c0f1da6038c309929500a60e0e3a08e351f9a15ac56291b7095d04ae36990890bde09ec1c28435243d037606e80bf025600bc10580890732058c09d8fc50325037609580bf005e082c0b183990112398440780dd103a0e0a407c12b017e00bc105801f04960ba484486d304f642d4253898c87b310fc2c18412872b37ec08192828707203c34d4165872a0f640b28382910f2b442b78ac6818b13bc8b880c486b302b47509282827f092c017838f066e096c2e7860d06b217c40a092a6825702fc1258c0f005e0e6473088d3252e4a4c298813f110e00dc0b1812b1f8a06440c980832131234e36b9258901f234c851880f0d09104e94b802f0c161acc2f98412927700bc486c037064210d43054881805e184c21a8880903b4a44193881c9207034c407c0e304291d8e5728ac115b6488c57340bf8ec616c405f41a3a0fa4a6425b40bf817e1d8c40781a311eb16247218fcf1e72143c34b480f91ea240c322880f15f9240e0d188f5164e2e0c5d285731f8d23d60d1863d0c96037c57f48cb8c9643b245bd10912c51dae77b8f8d09611d8e3b588b70c8a2c74465858317361d8c5a988f50b562ed42948e01179523d68ee85ab1769232e3b58ff4916f1dac0d18bc88ed7068c3b5863d1f9a15ac5ce856f16f61d8c5aa88b70b562edc78b8bd0916f2e742e185ab176d1dae0d1863d0c962c7a39dc3d123b51c068ee8bb48c1f0ddc50e8a3b1a4a28522b3c531116d05de22a856682a7054c33b869682a700bc2c481770d2e0814307414182a605022a4c4052439068e7e680bf0db2068c1e285488c1f19e40734549a2ea1bca0dfc64b23e9068e1cc827b0da600bc7608c4b07061dac28781650cf2039c46780830fbd02fe0df8647034618f405f85490b622e2a2a4c1bf0c7a191c0d18bab0a4a15bc05f86d7002e0f5e2c491c50a81068e1eb81a3035602fc0df86d712f20e6413d86d3068600bc307873b066e062c465890c87af25e40d181ab017e06fc323864b07ae183c58843d7834606fc32380bf0c9606ac30791071275068e4bc80bf037e191c32583d712ce068c58843d7817e06fc32583d7034616e448143d7817e06fc323860f0e0102fe0df863d0c8e02fc5e9422b8a220bcc07340bf837e191c3258b2312ea1b4c017827b23360e6404483430fbe0a7405f8885048e08ac704832b019e0f5c2c184af1f9e15242ce43d7837e191c5d08a41220e2dfa115d19b005e1b4c1cc827b0686022414e8247110a23d435a822b07ae11bc25849a98a522eea4bac1bf0c8e25d42dc81bf0dae191c3fd8fcc931b02241cc802f06860a7445f803707233e3425941bf837e0e445d385b122122e120a0c141006d18ce1ca82130c6506fe32081bf131a2e92235c2130b123f3c7218f9d1eba11ac79c498d8c820e442d891091705248e2928543025a49fa319c3d107e906fe4bc864d0c660e440df8b0b0c1f248c4d441bf8da61934319898d04f60e640df8b171cbe35fa0dfc27b0c1e19344a3802f037e281c88385ab15f906fe369827b07320d0c0c581be931b0e444c689a9a33609ec369802f073202241a187df053a091c05f832b228e05da05fc6d3017d263631983911247466c13d86d3005e0e642c480890fbe0a742d58343110a091c69c81971c1202fe17882f3017d0d0e1a192a28c6716d41c841a38732082413d86d3005e) (ReplayFast.packedGroup 6 0x472c3794141819a02fc0a0892b12aa468c48b4141819a044c30a8687015211f405f81410c9e2cfc4dc8a810f8a027c1978fcd0e2a0d342b58133034601ec0448cb917f60eac5644141819a044c30a80a9017e0b3c1428eed044a0502142ca4908fa264c53a8a5d150a20dc41a823d013e3fac1628df706060c1c81882a3054e0c042b58429083a068c868806101122fd45fd828517ed0b3e06680a9064a054c77680bf25de29fa0a9c233075641da066c2d5017e02a408982cf019a0cd42b7834502a6183a1a2d2ef0c1d0cd605f8113059e14cc06642d5817e044c16780cd1f9a15bc11980a905aa28a40a9c1530b7e42f44fa42d587560c9483b40cd93ba279c06689e0859f0b3c08980bf05aa3bb405f8113059e0b54054833501120d1411e8cb912790d1665c8914866b0f84977856085ab24a449889352316244a167d105026a02fc8b3856f22ee2a32089c5b7022505064cd823d1591044e08985b302822872112c0891971050608981410152398429985b3011232e44434141815202fc4c98a81150a277c11e85e51f9a15ac8e286048227044c20c822524b615bc2d9895e8227044c0a0422582824414089841908f616cc51441138152044c3848c01096d050605f8141044a24744988935233e244a112c141017e089420c82cf06ee40c44f342cf817e459c2b785b31515089605480bf02261c2425b856b22ce3f1c4f04141817e16cc2bd411389de16b47188e2c81bf1b7c06f871d1421037e2b7871d142502a605480df005e0b5206fc113028202a411282cf01be391c57f42cf8bd219b482983450cb1044e16785b102250b3e08980a9059e00bc94b92931116102a089c0a9005e044c16ac25b0c1a1ad4205411382261914325814117062d6c2b9841f0a8214945d241138b660b3c054802f088a092c49d80ab867a102a054c0a90b6202ac0a08113163e19045914113815216c408980ab1409044e05485b9210e044a112c14108d22ca2089c0a90b6202ac59080ab02260b5419780a9044a14cc1a690730ad604b42918eed0b56153c20c8aef13460cd41d78dce866b130c58a42d5815216c405f80ab14d1089605580a9028202fc59789a7129208940898af105aa15ac2d58b190826130c20c918885ab02ac0a080bf0a6629b2055c6450c9a050405f80ab15521b0436f8571175502ae05485b901550b3e0a088ca8157421c05541bf863a437c12b839505a902ae05485b10c8a050408980ab0932127c4b989cf20122d52055c1410a6602aa089c5b7015102ae32280bf153902a60a080bf0dae06fc16780ab00e2044c2e7856704ae0cd43c780a906020c6c1c28641166a2aec88e9140870b05042e78ebf156d0cd60a091050b9d0b3e0df81410c96193432280ab17b62e2c12b85730c2610645c585410a4a2eaa055d087037d02a605582d501524a520dfcfcd037e050416785670ade2c343208b10859f06fc7e680bf0709089653688e5164d06fe0a080bf0c8a06fc2b98499044a2a0c5bd85b324022d041678956837f19140a080bf13d206fc2da8334837f19140a080bf037e14cc54141bf8a66053c0df478f929219044a545cf817e29b43208a70866b05042998645017e0cd22b3caff0c822c0a19aca83037f459c499414182824aac05f8335037e1e3c36086d70b62159c0df8141017e1b5c18f807082830cd42d88141037e1b5c19a80bf14d21b042b3c6df0fae16ac1e488ff1cb5050619a81bf017e1b5c2b380710282173c40e8821037e08cc4074821837e02fc36b856721ae01c240ec335037e02fc3c7c5b114d106de0cc81b68acf159c86b825b066a16c42b38c0f037e0cd490c90d7046602fc3c7880f9dda28123c7c991124e298438ed1a906d9159e2b385cf8b620cd22b3c1bf066a3f342b38b1d1c8e06fc4d191a31409159e05f8dec87af19dc34d41bf8c9619340df83d71f9a15c49558ba687af0cd42dc81bf066a192c3268fcd0ae22e9c90c849f09322d2c4e2900912cd050601785cf1e5239ac21b833b028106fe84381be871730546308c5f092a31aa0dfc3350b6206fc19a85ef241a3f342b890890832303c05f885f1bda257c1678b46871314cc54d41bf866a16e43258389093e15c424c81bf138616cc3258b49201225821c4c5330c9602fc726433587124aac19a80bf07160f5c53188eb0ace0e7c1c4825b1c41159e1c583d7017e298c500918521ae0e221ebc3350716193405f8a8716de14ca1c5c3d70712096c1c583d78ace0f5c2b78a0307ae15bc1c48567017e29942d3d1951dd90f5e2b380bf07ae47e22b3c567017e0cd4326857313c5159e2b983d7871237dc11983d6888f04d48e8910287af111c908433587124aac1c490d704b63f3436b8389066a435c11990890832303c05f91bf0b660f5c2b8878f093e25448048b3a88d738f471981e921750cd673080bf08d615cc19a8ac488d711ac1c444af8a82151c292813513c111ae84484478832496a1ebca631dda28021eac0e107aa493a1c4c0bf0dae0f5c038864b0c9a2a9c1c4853287af02fc7e683850713192c2b8857316d50e1636b91bf25de2b1419a8af714c60f248aa85a915f10cd62b78a65064f0f24480429981a60caa112c9a10c8a26ea111c2f3053d087e193869c825710dc09541138226190491c4113941a191452740dd8466184a05fc113017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c35d8061016a04cc882898112fa0cbc29d86de826702d4054812f02a604ca0c5c21307560a22099c32f0b1202241a6812d068e32e456640b5815204bc8f48419017e054c5439179126d0186112856b0266062c95580a92262067c05a812f017e01842d383ae80c302a48f484191c86022489892ab0c2a45e42d38153015211f405f8835106e2a1453a8993013e462480484c10d121a3c28b82c50582292411d8235054a01848688bf50c12300a112c0a9025e02fc8f48419044a14cc1c24225831602fc1124289868e0a140aa42258c2a0d62099c18b255602a489885f90c2a04bc0a9847d017e193c3e491e9083204cc4ac910912cd04ce5249179150e22845c788a3168626f425f8eed231204cc11a84c10df9067e12e819e834714cc153418b831616cc097418b83163c7c3f3812f0152162404483470449062e35d80a908161b7a097c0a9025e20540d1818b0c8e28ea0d1c12f0152205409785b70316191c4b881a30ad602fc054812f0316191c54d8b53179612fc2d58bb51f9e130c5cd84190a5213940d8859883470ca40c5412f9f9a0e9c0c586470c8202a409781a306ce1b0436f856b179209be21d8fce834704bc0549131059d04be0c58641017e04bc54e832f16f643bc4b9412f859e062c32080a908fa4aac1b3832f0a6615ac0d1841316fa223c4a98893167a26dc04f8eed097e08cc0248235025e484420c808923124024260868f0a2e006416090d11cf60a945fd8bf304de0a245fa4413a1de457a105c20b14fd0e164958e3712590d9610a8532831702a40c58395087e0e140a9836501510e160c583950152054c05f838486cb11f46fa8fce8317054c520818b02a60cd20c5c0a9059e0d9421c818a881715ac7e7418b831602a21b2c2cf0816104c0a9832f0d8212fc77685ab048208e42fd86ab135204542d5832f0d8218540a98baf169622e45cb84c30a5a3ee473c836505ca0182209c153017e2a82205c15317990e1621f838515410f5e0a980bf13c50ebe495856f12590d6629983591f8e29f21d3d1b314390e560a980bf15420e266fc8532870b0cbc06e834a86cf02fc53f892f026a3f5c5454359895e04d422384191fae08cc9088a8e868f084c448434586360c3a19acbd30c7a2f32194c647017e0e2217ed1ab15010b565c2856f174d0b3e0a982151f990a160cb8119032908960a980a91f9a02241128285054f02fc543864715010a161428647159a32e45124285943e32e456442258ade02fc112864715aa2a4465c8a30844b28ac5698cb9151908566fc86472289082e2b78a8a83c712d425b846d08a1054e8438010818b031436f40cd886a2dea062c6a10d821af49298a7920be2a92055d113176d004690080cd002223d40544011815200441ec80a9019a02ac00881530282054c05480cd002216dc062820b0112078a105c63d050a16ac3b141e3819a00440a980c50416078c572420b997228f20f1c0cd044a27e2062c0cd017e2a7431e8a9a8157428c1d34011815200bc0f1820b049602ac1a38010815702a406681531f9a03140f180ab005e082c05f8215110e0a161e491410cda18649288376842b043452f8a7f14ee20fc54f89e5125e20ec4ca91df23264384829823b046a214c0ee84fd09820f2c0fb8e88815700bc10580bf153a02240558a3d065e32e41a688131595078e0a980bf019a1aec05481e30c7a2f2c33685e90de619641e282a31c7a25c45bc8a9b220a28ea062c0cd1f9a02a4062856b02a602fc01781e30c7a3f3c218843d1106401c5e541e397922a740448215147a0e940f14215a34632e44ce401184b647f408d801083c70ce40898e21063209241b98e5c818b00bc10582e1087600cc062805706b1054e06680a9017e02241d580df864a0a8414f867d05fa1a62066c0cd0b6a053c066c0df019a02a405f83a502a505061d2814082a700bc19c8e2124fe044c719811b0cf209e491e8884828302240a68583032e064c0f0821482270ce4710811306ce38ca089c3391c423efc1dd40df819a02a4915839f238e078c192802f0112083c14f827907ae039a066c0bf0152033489890890832435c119847d0c2a1a1c2fc864f0f8e1f243ce811306ee050406f8153064e247a0a9c02f211210cc22090d709aa0ca47ef86791f7e0f4a06fc0bf0152033476191312112106486b823308fa185434385f90c9e1f1c3e4879d02260ddc0a086c11cc21a7418080df1d7e26220a0c9dd123a20344058987013e1aec273918906da0b0c07e84c30982132c16c904b010a1bca089c0a9019a435c1198ec3017e044c776892b221224b2089c0a9019a435c11991311d863bb411980bf0d3a0c04870899306da29d2066c0cd022605040a985b113ee42f42d587a08283044c06681530d820c940a041538b6202fc4f24113822603340a982850b6225c2142d1a30b6224620a9c113019a02fc2d8892e8227044c0668153044a16c4054808919722b7a112d1a3015216c4112899c82a702a41928113065e054c1a54113819a02fc08985b11535044e05f80cd022616c44ca4113817e02a40898285047a37dc1a8834b0db21a9c196860508320a9c18086990cf2197c2b586f3078a022425983bb0c5a3efc8b642a7858a0db40d983e914b50a1619286bb02830a1475e40cd819a050405f89df1cc20c9c4f94285878a) (ReplayFast.packedGroup 6 0x421aac8630b1d05260a48355092a125c63e435598ee12746f143378b7216ec22442fb840e05141b4401190c600420e3c1c71875071675081c485eb4474659420f86f239c40758cc283db07b430c861b1b4d07b66a986171abd071e6a981538916355a0a4cdd31b9a128c631413d8c5a40ea008c149074200441aa83a106b249fa008c3a10292071c0a481ed027a0e8402d83531cd6094c9778ebd24560c94124817f053e1bac8df820305ea0dfc1c5833702a6004431c8b2484073af41d08325053e0bec9158203041e04f4619888501ce11c433b919683db0e841ab86b107520da410182130b1e07b21b4c3a106d20fd21aac35d02fa3f2a0f6ce55074506866a08cbb0576352a0a4c1ed02920e841b381a106764194148835506ba0cf409681811b6e0e244278881166e0e545c8841f16c50d9e1d086eb0dca06043588e4a83db0e7c0a481a103da21d41098369025a0df419dcb0106f506861cf814906ce068419d835d025a0df60a0837c867705241b381a10b1e096c427838a834305240d0833b16410df61be8bb087474a940c941a383460fd21cac54717210e2e1cf8db687130e8471083a100c21b5c1489065108905260a083e102910cde19b88271f1a387a1b4c357054a063217ac29f06d60fca167c0f303fd097e1c58368829b2ea42e18bbe819b03346f48d810d1a378a0a4c2cf10ea0f140f682f502922c4c3948b388293084c43a83a120ca0e8c0f683c5074e05341ca83890ada25a4331927f029216cc9268b4d198e097c04f89c6872b0e841098875074e0e8c1ca414d878a0e240a6856d211e2ea21d3c3a103da2ecc5c9927f0a4a15b483843a39a36177a17ac2cf03da21d41e282f507461ca458943a3859e0bd42b581ed10ea0f141d0814d074615ac0f68875078a0e8493f812d0b660e2412f8e59169a0d944e3414d878a05341c443a38e5225a20a6d27f025a150c3508525175219240a643898e522dc217ac56b03da0e845d989231725097e1d0825f1c4107b61d0906520ce162c17a829103d90b3e1c482cf164a2f645c0908f17f22f3a1cac6631b710b3e1d0858f237e0b3a1c4c3a10dd60e84837867b22360e8437286b11c5e0d5c0bf818102de0fe469b8c5b1a1e3a8407981cd198e3c140ff42cf86e20b3a1c2c86306fb39645c8437b966e44cc5c8436796422df42b68b9e86cb145420f900886b305f482d433b973e2df48868bca866b108c35286008653163c6ac42fd83e63e720dfd2ab037d0bbe04f8cc485ab4aac12b92af05990b3e33d8db880d70ce403540718dae01c2162c0fd103100c607584fe805b00b4018426581f60992128c0fb04a10ade07982ee854f0bc41f742a586f61bea01cc06700710a3627987ec807f00fc146426d80d209b214dc065187d0a260eb87bc80630084018426f81f22172012c1d10049099627a8f2284a307440fe417782ee274a11ad2351175085691a88a4841736646d2847f1b6105de3cb89b682c7105c357863682a70a6c46f8f60829b198c490869282830184733412f80c21b72066c8550f0503162dd814c815309940a74061817e03143208061015203345419109151d033606680a90b6a058a066c0bf015201841058fcc815303341ec80a8819b01840628647017e033454682fd1f8d03362d880bf018a191c54d8061819a04bc2dc8060825f391c066c1530a66033410a8251019a054c1b280cd02ee0312066c141019a4aac144814f025d0536103928d041e02c2066c141051204bc2dc80c50c820504066853282830a2412840c582a602fc0628aa1028216e406281530711050606280a9017e018411a83950b0605344318089074a05048408197019e042484a8169053e390c19e8626846b08d40a980c5066908d601780a9046a0182062c0c504a316d4030418b8b1209ba062c5b505120944054858902a602fc01785b101120e940b180c51f9e390c1be843d056e0394069825306561702062c16302a6062c05f80c522124bac16a4289815200bc11ac25b046a0e941aa42518152162405f823b842621d41d08089034508d635a833b067a21f412842258596400a0c5cba70c7a2eaa0b1c0610152058c0c541a3832a0a14652418b80c2062c0d181778152162432380bf0112054c0f68177054e2b244178ebb137105de32380a901120e9405f81770ade2b4c19c882f1c4238cc4e1900b1a4e07cc0ca417782ee16020d1c18b015216240d1806080d70e94035927e83db0e9410988751a8e07b42a541a3815202241d28153005e068c16a8235044a2e3a11ac0a901120e940a9802f0ade2ebc112d27f1c4204f41198885206211b41d141a382a602a405f8225034605de7eb8e37025a10640c984b302ae05da112c5331521062e03080a9059e058e2f7802f074a067c12888cd0866222a099c25902923eea030c061031604bc2d881330c82058c510418b815204bc11a80610b6202fc0cf8589011247a420c818b04760a2423d822513e90a2611289f28477277c23d89e0846b018409780a90266191c11a85b1143d08d68f4841908f628aa099c12f0b6204ca112d07f217a07cc583413380c2054c5128153146215bc1eb40b5a3b237fa030c0610b6204ba030c061025e02a405f80b50c8204cc9298a830dbe12fc2b5812d01120d1c65c8aca8267190409780a923d222dc20c9178816b)) (q (ReplayFast.packedGroup 6 0x457c4bb43a78ad638da1d2c88307850e8e07d851f03fe0c141f243a180d2024427d8726873f050493b4397872a46845ff439589e6136c76f435b88fe0d6a1c8ce9d1d1e157c280869f1a010e3e020807725e603cc696438d841606a48fe438b9aa614046ad40d7960a2dc45bb85c301ad0abe582800f12b508c6157823087131acc3088530870b0a8c920438390963dc442340978e12025c8d382a086ff092c222890c81af035c6ee437d8bde489413d92870a1e0df418b868086fb09ec2f786d30c3e4a1c1c18cb086f708b4922860a827f101409f4373930604d45c8436f971a04d44bf4323937e04d448d40a9884602a2123ca570c7629420b2c089002e1b4c13d82470fbe09e40b2832308de138c95a84b084b7096c5ec43438b0a394a123c6d304f60d0c8cd824704f10da607080e30d0901f6771807c81eb03f407a8c5486cf1e6c746407b8e1a01ea1b1c4491b310d5e04f84c3199d0d562f18b6886a70eac18d9076868308f404f8cb68347084c1d580890b12068a173c36305cd08c62fb8230867b0ec40b140c58756031219ac0171c3900e6024803885ff03ec483428d87fe0a32173c2e70a6d00fe24e803e85ab198c34842d385be492a158c0f1103d063e3a0818e84f30224458425f82aa065a118c3410461094e18d82d484930ac41e9423b83b6180a112cc1704bd015e02b8224840735d436586cd175901ae4e3809f169900a689a8b7c802f005c619833904060e3c369827b238239547c28119049222fc014836f1f1a01aa114c6490669069646188ab06aa396200bc229074a005c19c8279034a46c45eb900717a906961d28e210672094c93f823b002e0694169423b874a0ce41298e21049208ec93f429996e22e3422e8b0480db0a6403642fb867a2d92169ce3302364b6a0d2c3dd03490b4605f86dc84f3080c12cc0bf1ccd095633386ec847747f4135820b81c20acc1e04203874a005a0f1cb3715ea130c58d41c5813e0b02072c0e50501058e2c286ea82930a4434e4133a4ca351a00bc865002d044e0729150819b163437540a98a8e14f42a0406b8bea058a00bc017186601ac41780a9019a00cc19c85ad0265035e16884a318fe31ba00bc017186601ac019882f01520ce42d48133019b0384089407183c637140e28dd1090e372200bcc3300d600d493f882f067202a400b80710dca35ec367818101ad01c6619806b06720334038840f05f501c600b80cd011230cc0358035105e0ce4054807101af0dcc1054071802e02a44178071029218d2066c017186601ac19c80cd01ae30cc03580350672005c06683731d9a390422480a924fe3884417823b03020a440be816d0d36197c12a8203248e450492a420384060bfc0894255a37e078e0f18840847730cc03580350672005c0668373015220bc105c29f0632044a06bc6d51f19033641780a92542044a038c6790225005e4178e21046649fc7668e410152033400b827d00e211e4072811280e309f4224812d01ae0604038820b163a0e5c7bd8b1e841708ec420856d038a2d1c972913a80e31124038820b047737140f1c2d31b9a12246e341c5892612046ec40d78892097c03886eb0ad6151c2a1852515da1094585407195fe2c0c55790db14c5005e619806b067203347208e2104663b34054801701121b543b54017802e01c42c78255248e0d4c82e8bce80e3035c03840cd9d9a390493f812d186601ac19c85f5019a09f43678e1108921ae47c6856b0302097c291854315f50336619806b006a0964066846d01123b3472080a9105e49fc19c81e30476071485d922f077508ee944814984f2044a066cc3300d602a4766882f24fe04b47108e41067211242c791bf06ce14d411d814905220a1c1b48f91019a05041ab43698bea0ce40b186350c5611aa1b3ce410b790d1e3318b9285330a641a38b8686b3229c30343538c0e417414c425984b241121a3c41f08462d7214cc42108462d1212dcdeb1649035e06b8abd079229ca126c0e5053108ee06b8b2484070f7c69a8a58838b0384067832a826706a447640a990c602a41cf80110b1216cc8e7814110ea022410981951c42096c0998381068e0d4c0968285049a22ac47e88890b52479c8eb4133815200442c4823a81530044044839f186620bc035803501520d7480040a990c63b3400891cf015220bc1cf8c3300d6388493f83d500660ce471981a9038a00d40968089040604cc030835706ba0eec1e28b6d06b10d769178bfd053d0d664738bd686af1fec5c98be322d22d92101c01101120e7c10180de82670504054882f073e0044619806b1c4249fc1ea8033067238cc0d481c51d9a473c43181331c4208cc1ab41339d9a20bc1cf8011026630cc054806b1c4249fc1ea8033067238cc0d481c510c6022483783590ad6078a1acc1411d9a0e7c710927f025a08cc5e78cad070a2ec21abc357179d071626681c486af32b43038b5f1ffa10945c441c5886207121aac88d11e509361248011049a22fc1c841c5838a13ba19ec42517250bee23684110daa1ae2038c071167243f459941459a0e36241b18d56801f306c5f78485194e003c0a281af19b10836400880319ed0516672848519cd004617d8367073e0bec0088145041a0a4492e414580220d540a2839f05f600441c6835d06ae0a4419e820707ee32940c842fb85f6) (ReplayFast.packedGroup 6 0x1a3c15684ab1876042c13885db1c260b1c27c8d551abe4ae42cf8f90855b3d6415683d70c521a6a138c43f1aae03a46ae862f0d1e408a001cd5b0006354c2238cbb04e234ac08282b185fe0ac46aa42ff820a30ec01d8d5709ee10fc8208d5701a6136427092291aa109c604580691aae13dc21f80e903a209c417f8727090a30ec083846d1a9909c61be8d5709ee12bc61d81071a9a0b7416c8d4f1a9611ac3d3879d0e3211ec6aa840309ba09c4237447b9aae03a406884a501de35047df82b5076e11ec05344a589b2138425244af86fa355c27b843f01d212143d4851909b213742708d55094b354420387d288e312143d4437d9abe11c46a68107187604246958069087e355c1be866b094a3b5a242c43f09090df6695808b1aae10fc012870b06f911c604580691aae10fc16f868d058a0bfc3d48d2b1d6604141be446d8d1e3572223c10301fe0a7a001cd571ab613dc001846d1aaa10342388cbb01fe040c61d8d4d05be11ac6af87a90fa63acc274844688e3356c001846d1aaa10342388c3b020e353416f8d5f0fa616b471844719aae13dc2578d4d021211c2257c43f08d612963d484859d6618ba238c46d1aaa355c27b843f01d234ac23887110e2a1d643d785190a3e1364701866b2572357c7c885a51ace11ee0d78d2288e310fc317446d9aae13dc21f80870f521e9c759879d08da3534081810706fa32ea236c43f1aae0b7416c8d4f1a9611b465d84711aa218bc4218c3a88e32ffc2c9846f876e348a236c43f01fe19fc61d4447a5e63542043c43f1aae03a428c84dd1976040c2238d4c8007355c6ad84f7087e021c65d80ff020604046a68447187634ac6ab843f01d2018c3d487a51d660094001807688d710fc2238d56810f355c6ad84f7087e03a4069808b010e340c03281db0f961cb43d287c30a32136427084dd1aa2355470185910b8e1554234cfad1ab1021e6ab8d5b09ee10fc07480d301a2032c0438d2b020a31a461d8d4d007601dc38a87af088f235c6ae42b1987600ec6ab84f7087e4bc2043c08b1aae356c27b843f01a2111c0128063000230ec0838d4d010e35541588451856a0af415c8d411f7e352a043c0631876021c70d4447887e355c074870b0f4a146427084dd1aa2355470d84a9258230ea21fcd5701a611f421f8d590926121c6a88f451aa511166768441883a355221fcd5701a610fc6ae84951f5a354221fcd571aa610f62448d5c88771c940e6843582f2340a219c49d1ab910c62528d5c883b06ac0d78d230236334217cc7f901de0ad415c8d4105f2352a1bec62f18750dbe1c9837c868335a45bd42958ada395a131d0ff14ad08465ea812b82560d04108829504c60dbc4bf8b8d21de2f941b8832d0d4646d4130434193aa098c4bf8295171a005c528836f237a2f7418cd04d21c2106406e42958b622f5210ac3c50429098e2da8bd4842308445748263078a16c45c683c9155642c45f281990b662d8493085a91785098e605865f04c508465ea8bad042216cc2d88b61171a27b40d18b3284c74924379421187260842130d1010cb108461e8906117a904ae00b8a50816b03cc3b34071802e00760a0801d00e21a7414786ea80e308442d485b50b6216cc03885f900da02d4095894f16a2448c5a2412b816a16c42d9821100e217e4036801d046616d409582631a4a0dca102c939026a2a22095c2632122475a05ac0710b5216c42d98a391436289c05a885880e300742da85b30bbe07cc0388a4b124a286c05a909304ae263a05ac5b3143616c45138211141e107c2d48a390a4e16d44928377098602d2038c5b1042216a42da85b300e204ac20c9089040a09841b78295026a253c20f894c852b2d14911837284c343dc00e420596ee2d4420f8b1a825700742d485b50b6204ac5bb896f026a43da095c5b1003a08442da85b30bbe07cc32f90f70426204409581350a4e253c1b984c31bfe0fa41f3865b0cde1392095c5b50466256c4558b4506e6130c9118eed23120dbc54489bf211247cc130812a80e301b44bd8bbf22462e1a00ec2110b5216c42d9865f003a3f9430992950c1a435c7998318803b35ec2da85b30bbe1a7418e8295042216c422485a900e2143c701801d040a233a18cc0530bc21f3457a8b1b1a322cda038c0710c26283c5968af5129a26ac0368340842316cc2ef85b5042208140a085b103e6421c34e8d7b0632390c28780e70fee222441588ab10a62022106c5530839007600e802b0fee222441588ab02aa04d4106432186424b8220ec4810c4a1e543c08576882f168c4a244138362010c088808d00d2140c16f80c90e4a3a5438c819d0146164426c84ce848f091c5254411811e3de2207c0f31d963b72205c6890a350fe60a08aac87df16442e543df8646263a1eec50505be0744183876687af0f5c1ea806116710f6636e86bf077d0f5e1ea8e6716710f561d886eb0b162c8a1e0d03516650efe1ea83c1077e398455843c187ae16d41eb85af07822c3458888ff1a150f5e1eb8af707822c3458883d922722c4a1ecc3bf24122ac21ebc943162204d41df8ab107822c3425f8a652272432458940df81be1bac0c38ed4877f2c3c1e08b0d0cda0efc1eb913f14c90f5e1e0816716190f5600b8a0282571b4c095833f1f110f4e6789005057d0f066b7814116250ebe24587d88753))) (q (q (ReplayFast.packedGroup 6 0x60470d8c3b1aaa125c02092f309b60ffc08041038a9a35446ab8539000211fc1fe81470302015461d8cbb00824bcc2708101a1861c3207fc1410af103be2468d5c81d3015c14e40d390e20a7a068c02f1ab9033e179850b1e39032e078871f0145029e24a8d5c814b05d4681408589f213dc6af889f1ab5011e2708314808b357c1b08d548007137428c4001855a011c6ad80031a56355c27b843f01d2022c05285190f4e1e943d587190eb2021412880a30002011401d80251a8230ec1488d4d0606029a042c0cb19da000c6958085019e06ac0d7840a814b355c27080a51aa1032e6ab80471ab6000c69584f7087e03a402181b3030a354405280c99772028a052c0851aae034c26c84dd0e9e3552001c0471ab6034c06780d110ce042465d8d4d000633b4064874b014a07f469181d7036204440cd40a581921c6c06780d101a6219c65d8105187600ec0428d5701d23e5c3e780a51aa2355426c874e8193033c06880d310ce32ec08284851875000e04280471ab6077c69181d70006033c06880d310ce32ec0458105187600ec0848d4d1aae011c6ad84f7087e083c16e82d91a9e0ecc6a540858b2202140658d2301de32ec0d781b11a5633b408281090192016c14b40c98006164404280cb1a4603bc65d81b119da04742d580c881df000c2c880cb0b56348c04281ab020234ac0d68ced023a0ce43f840cb9aae011c6ad84f700060ed46a783b903ba352c0658cbb01fe040c0808c3b1a9a34ac36d83e30eb20b3a065c003076a353c1dc8d4b008e356c0ee8d5709ee03a40658d4d020e30ec031848502f5032e00183b91a96023c1da8d4f0e1e011c6ad81dd01d203bc61d81051a56032c09240ef9aae011c6ad84f7087e00ec1bc408581de34ac08280851976011c1588d5a81df021465d8d57008e356c27b8003087e03a40e8810b1a9e0a9468181851aa20ae407785c68573011c6ad80d30abe15542348d52830b13845dc8f4a8217011c6ad81d101d207ec065c0471ab6355c21f875b0f5e3b5c37786871f3e357a042cd57008e356c27b8003087e03a407f8103020230ec6a68d2b00c6032c1528d4f07ee0f8c16e82510ea60bfc0428f9d10ad03be3e1875b03f5032e0808d2b01fe03a468190f50eae3acc08540838b222ffa023c047010630ea043c1cf039a353c1528d02808f032c69580cf00e603bc68181cd02161c4438a87590f5e409c0438d55008e061465d40478366011a043cd5709e6021a091c6e91a4503be00180cf02460cfc0b440cb8572354406580d301a221dc6a680cf10ce32ec0828c3b1aae03bc26c84dd13663552077c43f0c5e1c3438c803b00061ac435b80e901961fe407780a3056a07f46a081ab1a46017c19a81b1110610dc19c874319d90ae606580d301a221dc6a680cf10ce32ec0828c3b00061ac435b843f1aae03a427082b91a463dac3fc81b1056a0af46768d41023a016c2ce833507f617e486642b9819e034406988671976355c27080cb10ee35340828c3b087e1fe40fec0030d6a1ac435b82b9102e352a085cc3b087e3b72064c1ab0013005c0aa4003855a042c06580d3000603440648d2b10ee35340048c3b087e11443fc410b8006355c26c84dd09c235544d98d508193002461d803b000610fc6ab92070e1a1c4438a87190eb21ebc0768d230192354408584d909ba11ba085c43f1aae03a40678c2b0146146467684f3088103260048c3b007610fc90387150f5e1c3438c8d570006033c2708f4b072a30ac2224047883a33b2004c003087e355c07480cf01fe041465d8d2b001235442708047035606cc0d78ced1a4610741358d550b2213cc1b38bfe808f03fc65d8d570012354427081071a9a10fc0748f4b0e421ebc2368520801300244218d52801303fc65d808b020a34ac0838d4d008e35640018d5701d2042c6a8800909b213746aa8407258a105c2c88d23035e072c0648623033a33b408b8412819313d403487511d2a1d1c3d780c90ea61b9c18281fc8013355c27a81051a5603fc65d80471ab2000c21f82650f521e9c756879d0e3230ac67683eb0012118c223c557082705b468143eb81fe32ec08283eb1a55102e1358d228217041469580ff1976355c27082650f523ab43c48e0f11664af468140478006355c074810b1aa6102c65d8447020e04146a68d2b0826354427080471aba1a3c1ad87a70f3a1c641f5c3eb08d5104e22381051a56041c6a6840b1976355c0858d53000603a40698053095a11ec26c84dd1aaa101c20b844b1a4615340e58ced082612946af447b888e102c65d810b1aa604146958d5709ea10fc07485190f4e1c64615818119d9111e001840b01a6042c6a984471da234aa223ccbb1876355c27a856b087e03a4242871b0eae1ea42238d510a3203b426c84dd08e3348c237d2c71aa911ae07480cf1856028c32a8444888f18bc38687050e163a3c01d84e10ca630ac72c8026881710fc07f8101187634ac76e8d570216354c27a843f01d21c543d7851f020635341bec46d1aad0bfe1e283e304de0fdc426410b82160ab62238cba8217034c0018d5d1b96354421f8d5701d213840858d4d020e30ec23882c71abe0ab495c8d550fca1a1c70242c789f2102a156cd511aae1384001843f01d23e4446382718d063552085c0031b9635446ab84e10136034c6ae843f0602) (ReplayFast.packedGroup 6 0x354c0bf8d57038e13d407b815f1aa215340c284d90a32066e0a387a8830b057c6a880f7025200046fd92a71976101c3178d550e2a13743bd417f8b12000a0afc129020e4bcc7718ede828716cc001413f89b213a4138413b89463572094c5b50005031e075862f018e1c446ad875910c100c66a580311a9903463a390248077074c01d80eb0946016c31784d909ba1c2c38a8d550e8e1ebc96585910e9e1d942788d5f0d12147a041d1631aa9016e31780eb1ef9001616b80e68007020c6a88d5701a2000c0b58d03000a13d42798d531aaa12a404c8085053d00160028d5b0006016c6ac81290aae354c28687728253000c0028d5b027e354c09d81d30252348a09fc0051ab607940418d5100ba355c0688001080a12a42868d5d187600bc07b80e705ae301c691811b0376426412480368277016c6ac8d5701a211f471380270e1604ec47b8c3a827705f4001c0d10112000a013ce8f1d3a118c00a815c8007355c69580fb000a356c0418d5100b6034423e8c3b004e047c65d862f018e065438a81ef0f5e10746aa84f30005047e07d800100aa047626c84e91aaa13cc7aa40279876355c69580051ab6020c6a880d108fa06ac06380271975031e07d803b0c5e1c3438887190eb2028c81580ed09b211c2013c1ab1876016c6ac8d570382348c0e58f52800b016c6ac8d57004e06ac0028d0302da30ec08e80c71a550476002816b1a05031e0e88f52800b009c0d58d5709ee016c6ac80d108fa076c2aa811f1876031c74e811d02ba34ac0028276823f009c0d58d5701063544068847d0952354c08f817d1a55009e6ab84f700b6356406880271a5605ac681811d024a031e23e80c6823b15540ed8e9d0f761e8c2e38d230b22077a063c0f71e0d009e02d80d1004e07cc8314027810635440138119023901f607d807c8107016c6ac8d5701a211f40418d5b09ee04ec69580c71a0605b461d92f304fe1c540d587af020e3b7a063c1d101f613dc2aa80c70b8e164409f8d23022e1e8c763874503561ebc0838518827f046c09f8107035214640f487a90536353c39f83cf02bd04fe0d581c1030a32ea063c0fb0f0e1f0c3d5875b0a32031c87a413b9aae020c6ad84f700b635640b58d030aaa04ec0ed8d2303be16442e3817d0f7e30ec75992f28277020c6ad805b1ab2355c0b58d030f46388c38892f3024b05f461d4083810634ac0be805b024a355a041c41900b603440418d0302da12da041c0d10106022461d408382ae016c0f9807380e6065202dcd5701a211f4000856b02fe06040b78d2b1876340c09d8d53094e35446ae92f3005e1c2c3898eb30f361df409f8d5b0106348c02d8d4d0d1e3aa46a786211096357a09fd2f30e2a1ebc388875901f613dc87a8edf018f06ac08340838a1a17440f58d550106173202dd2f30e1a1c143858e9d005e01046a981cd00c603ec04681170b0e3a4c36680c7004a1f2c27c84f31abe35547c9840d027e1bf410b803700b6050c6a081070e6d04fe2008562818f4bcc3858e9d1d261c543d787110eb201040e680c7074600041e3870f107a06ac0d78cbb0592483a09dc17f1a5605bc68181cd030230ec0318d5701f6034423e84f5056e157c2ad8d5b027601746ae802f027e348c04681470e361d2c39380811a9a066c65d81af259640ac2ca40818002020416e8d5f1096353a0cdc1811876018c0bf8d2b02de340c0e68d5701f6034415b855f1ab604ec02e813f1a46023427a847d028e1c9c14e847d1dba1c2c74e8e930602073475081ab18e6103a0a3cf21187504fe6ae8c3b00c6034423e85d103d63554790802f09ea00043d483a105ae039c2888d5f058e104416f84d909ba352c6a69043197504ee0c084550962034208fc0fb07221d4c87a41078002136427080551975034608f80d102fe34aa068c11f030230ec0688d51027604fc2198106827f03446a8800109b2015465d84e11aad041e1df80d11aa204fc1fe8106827f047c0c08c3b01a2354402080f300ee1c34382856b025a3964215413b823e060461d80d11aa206ac6ab813b1ed632ea09dc1ab0382348c0e5818101f630ec7a892f2823f009c08f91bf1ab1047e6ac80d11aa2047c6ab8493077e04942238d531c223d62092c5cb0b2230ec979870b0f362ffc6aa85090ee649942e9411f9ab61b5c6ac80d11aa208346a98e1b1aaa047c61d849b11fe16442ae8d56823f03446a8816d1a06355c2aa8493077d034608f80271ab203446a98419025a355c24383bf0aa2151457d411f830230ec013817f1a5605bc681858f01a2354c6ab81c7056e157c6ad811f07aa357434786891a9a357c179842e823f1a5c288906f1da5034602e80271dfa034408e92450bde047c36791bf0651047600b87e681a3034409d802700ba3bf42028037027e00b2085c5551e9a356a080d2f30e2a1ebc1ca8104804f355c0138d59020204246ae86eb00c22c92084c49f1ab9040e31787110e2a1d643d781030aa6155c6ad8d0302d634ac07682651a46137420b8d54820718bc38887810ae904060138e43004e3f3c0a38027000210e46fd84a9197611f461d862f0e221e046ac853901fd009e2c1802709b20402013cd570a9a35440818539030230ec02092f30e1a1c14013842b020f354c1ff81059c363552081c497030230ea080c54d1aa2355c29c81031aa6)) (q (ReplayFast.packedGroup 6 0x33b4021862f00b613647018417006316440188d2281db047c6ac86871aae03c40018ced0086354c24384f50196136426e8d55080e03b46958e391aae354c27a8d59090e1a1c6ad87e30a3e30ec3d2839102e2340a076c4f5000633b40218487019613746aa84d901e21b9c3d5875903f603b40e88d23082e356a094c4f50285047e08f86871aae03c40018ced008604a46a984ab1c36355426e84f301461c843d7851c82ab061c69541298d0e355c0018ced008613d40948d510287138423f80ca8253355c27a8687000633b402181291aaa137421e80ca8253047c25680531aae10f42038d5709ea1a1c0018ced0086032c26c910b0899047e3438d5701e2000c676804318763dac6a8811f0c5e016c38a84dd0f5e35540928d5309ea147a092c4a71c35047e6ab813b187504760018ced0366031a08dc08b000633b4000810f03b63a8c93c82d70e7a212438c8c2b1a5500c60018ced03620444385870d0e8e1c640ce800319da06c400081d703aa356c6a7850910f221c4018411981f23c3a083c62520b23cfa082cd03021e3402074c5530abe10d46ac400980121014074805309524352074c009080a355c0018ced187600f407b80e908e6038c2788d5d09463cd4080410382361f8a074cd57187603dc0018ced007a000423e84a700ee357438587110e2a00bc74e87590f5e03a408084f109f2039c1118d5e820300bc000851f11ae1a246a681591abd03a66ac800319da01746ad85df1f4e0784681405d800633b40f781e503d6340c6958d23035a43d2004cd57000633b46a8800900ba07240808c3b25e603dc388875901d213dc6ad85db03d634ac69181ad03f503a66ae8d5718764bcc38a87af092e3b7c46b84d909c235340748cba820307246a88d57000633b42558e1b1aaa024427984db030e34ac0bc80fb0442340c65d806510a206ac87a87670eaa1d6c3ce87af073a147433286872286357a02ec0091aa2355c02e85db1ab613dc08081871875040697980270e2a35543d7885b1dbd01760048d511aae34ac02e84ab1c3610d46a88d571aaa136c279809101f6000c676800100ca07341108cbb012621440d590f50ece1d543ad82d70f3a1ebc073839d0a3a143c3328d5e80bb30ec01381a91aa9009e9798ee3072900260018ced1aa2012c6ab8d590a7e124c0048d03021e017469585df039a143413981ad1a4607ac013405da3d200246818d511aae3564249800319da14fc57b85550205002600481711aa2355c61d8055896e0402004c5b50011009e2ea85910b4640e46aa40098bbe34ac6a88d571ab2124c0018ced0a7e00248f48940801307bc0018ced000206cc0d68cbb1efe348a001c001000604a408280271aa201546a980091a0604646ab8107023a05b461d805d02be32ec27b84f30126483c3f88d5b1aaa05ac206822f026504762d5816b0bbe07bc73440099aae047461d800900aa354c0138d5102be13e47c98d5e823b002404480551aa6000c082817d0bbe14347b340739ab2014624c8d5c8013055c0948003001201cc61d8051002e16c40aa4073820a01ca004c0030012040e2ec8d5a8013002469181051ab21e8c7118711024a009c6a892f31aad00260138d510012356c081817d1876355c27b815e8207002408285df000500260ab81050252000c0f58f6504d635542d885910206065402880088207009c6a8817d1aae0e5c61d40418082481a02ac143000204a402a8cbb1aae04146ac80271aa2120409484f5020e03c40af851918761ea40b68ead1c1e340a013c0271aad00ae0778d58804f00ac6a981051ab204a400084f5090e040c3d487a51d6604746aa811f197618bc61d816d02fa340c6958557039a009a08fc4e900a9040e0158d530206047c0828d59090e13d40bf8c3b01ee146426c84b5254d05fe0158d530206047c0828d5902fa34ac13284d901124a9a08fc129002e1d0a08ec1051ab2121c0948ead1d6637042ab84471a0630ec0b5862f1a56047c65d4103825200040818033080e16dc6aa8dfb1976137402e817f1875040e29c8d53020a3564243817f187603dc0cd80f7020a356424384f5023a146465d84d9020505fe29c8d53020a356424384f50006111c1df857508721ec43da8d5d1d1e1ea446b8dc108ce35346aa81ed06c21d940be85c882bb14244a290a109b232ec0788518805704146ac8405005630ec254816d1a06042c6ab808382120efa015cd57037632ec015805d09b21374041411b8d12357202ec1051ab2128431787150f5e1c443ac870d0e3203ac094851909ee13e42798d5b1abe35547b2809905f2348c6a680ed010a34aa015c40500ba04146ac81290006000408681190236340c69181d3005632ec90780551aae00ec085815d0e8a1ebc08e8c3b02fa16dc2ef844f255649ca08ec1291aae000402a81051ab203dc250813e807711f42548c3b01ee0472015c1191a06046c69181d3011a01940158405020a3564000817f08fa12a461d8d5d1aae03ac317803b0e1606bc74e8d2b0f46356c0f2850d1f26039c6af82d71ee905fe08c8d030236348c0e9810d020a3564085815d0e7e388c3ab871101da34ac0be8c3b086218ba082c003030a05fc0828d510a9a10142d992a6820b355c0bf8185030230ec0af84f3020906ee0018001025216cc02a41a98b12386a0c2c1811876) (ReplayFast.packedGroup 6 0x15465d8043009e00346ad8d59000633b40008d530aa6011405784d909d2355c6a8865325ee22ca022c00d1ab635646a985530716000c67680051a46044402a8cbb0356041c6a884e9051216446ae876503da18d48f18b9c808700346ad84b90086355a006c00d00aa13ac65d400d801a008c71c400d93663544284800319da0014691811100aa32ec6ac8001015e06ac79f872f0e8e011469584d30b22067405d81d30e620032022c00319da35640028d230222072c1398d56801b340c0b88c3a800b00146ad800d03560282006cd571ab2015465d80051ab614242d190a11aa2000c676800d1a06043c79f872f1d1e383c44a8d52801b015465d80051ab633540de8d2b0b4614248508d511aae356400684d909ae124c0018ced0a7e012c1fd840d0856354c3c487a904c900360028d5b0b462d5a002cd5700aa32ec6ac84b9000633b405b80b9037a34ac0e8809b01f607ec3ab87530eb61cfc3da87af1f4e340c0f380051aa213a40638ed7008a1342002c0fb03a207ec3ad87af0eae1ed43998753013212e40018ced0002124c79f8ed7001600340228005004902e605b8055197612e46ab80431ab2000c6768c1709d235442db853f092602244a040b780aa32ec25c8d570086356427b800319da06ac60b84d909d2354429f8493016e14643d487b501fd02de6ab8d5900aa32ec0d584b90086305c2748d510926000c676804b09b21c2427b8199017202dc07d80fd1a5635340b882c91d42340c6a58d410aaa086c11d852f0b31010e61d80f70085028e0d588ee8137000c67683fb080e10346a88d530a7e12042a980bc80ab000c676805500b634aa02ac00319da015469181b10029015625c80a300aa356c61d8d590192354c24780eb1aae00540d58cd50135032625c80a300aa356c61d80030192348c00a81ab19aa064a064c40d000633b40d882670285028e05181591aa2141c6ac800319da355c00a84e10362348c0b88d03019222546ad40c981e213dc2aa811a814735646a98d57090e354c6ac800319da355c00a80f1035606c469181710137340c0018ced0136356c050c5a31eca00cc70c409b8aae043c27a81db072220cc3d287b10a3e44e42bb405f800633b402dc1b30029015661d80eb008735646aa800319da30ec01e8d57094213dc03b87e30e161c447478781008a010c6a8862500aa354a022ce8f1aaa141c2858d531abe154c34488250c3a1b742bb40439ab2355c61d84a109ee000c676803d00ee1c543d7851909b21c443c0874f0b2200c470d8d530282154c2bb4031987635646ab84a1000633b401e80770e163a747d38d0300621c543d784f7096a04046ae4031800633b40f081e7024634aa00ac09b053e026c61d8d570276026c05182b518760054022805f000633b401881111a4602540878d03001604340658d5701e2010c000805b0c5e136426e8eb31aaa101c44e8417044e356c6a584f7023a34ac06782a71abe353c0ee8410813701140018ced0062043c68180cb1aae35741488d4d0d1e02241eb8179093e3562022c00319da00c40878d030222348c0f380cb1aae026c0008d41053a028415a81a1057a3534176832b07c202246ae800319da05e40b88d591a56127c1eb82010d12137402240a19aba0a746a0800319da00c40878d030026032c6ab80f10086028438d875d0f6a090c1228131011205e46ac849f07ae191c2bc40a38faa30ea018c0151aae000c6768043006235640518407018e032461d805b0c5e13643868e7d027214e408f829d00be12d4225411f800633b40218d570062356405180c7019230ec42d805a819300540518159019103b62038d291c05032606484d91aa600540188d590146101c07685531c72356a076cd570146005420380c909b2357407686890fa6357a076cd571aa613d40188d590146031c078851f0f521ed403085768193355c6a984f50062356405180c701e2000c67680430191031e24382671aa5028e0188d591aae04240018ced0086355c6aa84dd01e2028c39087af0d0500c66ab80f1000633b402180ed187600c46aa8f27205500c60768c3b002a355c0788003013604946a981c7075e1c2c74e80c71a5600c46ad8d01014900c600180f1013604946a983af0e2a1ebc27a84070132176c0ae85d10061031e6ab80c7002903b62b580150832355c078800319da014c25681871a5605e468180471aa603b46aa8407039a010c110922d09b2344a076c0f1008613740518c5d0e361cfc7d2855b0a81011e00a81871a5605e468181cd1aae000c67681251aaa137411040159aae35440538d571aa23d2c38d87331ed630ec270800319da010c04d80ed1ab2005429c8047026e047c6a984ab0012386c2778aee823f3d2c38d87891d5a1c5c270808b00d204a41fe8275085a1be411c8f56808f000c676810f086900567a5871b0e6603c40218047002a04e2076cf4b0e361ccc078853f1e7e005402340cb9aae03c40018ced0086047c6ac80cb1aa2124c29f8f4b008e1c6c00a81608197047c6ac86871aae000c676804301da355426e84f30212032a076c0ed080a047c6ac86871aae000c676804304ce055c6ad84f701961f8c26c8c3b1c06014c2548d2882af03b41338d5702ae34ac0638c3b02b312a470d415781da099c202800102e6050c61d84a925423fba0a1c0990006)))) (q (q (q (ReplayFast.packedGroup 6 0x2440018ced00021cac3be805f1976024c027807d035606b40568d23056a07ac07382f30ef2353203ec1cf000a355404887cb0ea64aec6ab40138026017c65d407380c601ca00ac0ef1aa5004e0048d5b002600546ab40138086353c17581cf000a3554048800319da004c61d8063007a03cc039ce97240d004e0098d510086353c1758d5b00aa354c0348d57039e00146aa8091000203ec66d87670f5e016e0d5813f1bf501562548f4e802700246ac80051aaa000c676853f002601940058d0300aa015c26d8d5680af00146aa83ff000633b4025842b0f0a1e2c3cd8735098a04e42c881ab035a44bc6914055801201ca009c0091ab201440048d590086353c009804181f6355a009c0051aaa02440e782eb008230ec1ff800319da14fc02587270e4a3ec439987891cde1d4c21584d909be32ec0278c17253206ac15a81191e7e353400990430556352a020c063093603cc74b8040808f04446914043801235646ad80051aaa000c67680011aae017c07d8cbb0126212c6af8043187600f401384a1240e1f8c6a8870b0e2a1a3402c876d0f5e353409f80b12086015c15a8d4b1a82086c1554043801235646ab80011ab6017c65d80931096357c00a80fb0086354c0028d5508063574344900f1d5a1ea437340438002024c4258d5f03e200146aa850d0086039c43982d705e2352c6a682c50d1a1eb414687c11aa219d420284a91ed100566ac847d0926121c6a88f4f1aa500266ad80091aa6005421e8d56808700140008c2f03e221cc83d40239d5209bc3bb4015800633b46ad8047187600f407980770e2a1ebc38587471d66010c0048d531aae017c65d8059002a340c0e6802300a900566ad804300be32ec02c80931aae00541df80091aa600146aa84fb0806000c6768047187600f407980770e163a3c23286c90e2a1ebc75980690ad602440f780550396021c0e78d231a9e048480583811dee00dc10b852b0df1015604980051aaa13ec2018e8f08ca01a404880010f960b5c04080e71a9a14446af84110cd2352c04d851a808f017c65d80150086024c000805309da37ec05885b9066e38d41904043800a35540048d5309f6100c6a8805500861e9c386804708ca01a40f980911aae0e3c07d87e5187610ec343861505ae19a47f88d5e80ab35440028d550012354c27d800319da355c07d84db004e146461d87a70f561c643ac8c2b197621440d5817921ea340a023c0051aaa00246a984fb1d5a1ea46ab80fb09b61462021c0051aaa355c3ce83ef17fd005602185890029010e23e80051aaa00246a9840309f601a40018ced000212b46ab8c3b1aba03ec01e8077005e051c385874b1d1e11940f6884b1a9e073c0bd8d4b0036008e0f58eab1a4500560048d51000a35546ab84db01f611f46a98d5d0962005469181eb00460d6c3d487a71d5a1e7413a8bff03da164475c4023805e000434786891a9a08ac6af4015805e00146aa8d5709b603ec0018ced0096100c27d80690122000408881ad002a32ec02187d1058e008c6a68d5f1a820bcc42587b71a9e1e1474586f91a96085c16482b2808706b40e5811109b6012c201806901221ea43d38ead0e661e2437f87491b8209d409b842d0662179c0ce8529221d008e0028d550fa20a446a6400983e600146aa8dcb1aa2355c00484ab001b009c61d4009801a16c4004400d9eb241bc006850d08e6008c00080030b1e16ac2dc8e2b0b9a02bc0c681eb1976206c023400d9eb216dc004906f0b1d00160018ced008634ac002805b1975001627580431a5600346a88d5701f6001427885070a12142c6a98d5b010a357c23f81d103f606ac60b8c3b1f5201f43338ed6800b02846ab80431a5600140018ced00aa02646a98e031c36426c2c884ab1a461ba461d4099813230ec60b85af09a502666ab800d1aa24bcc388875909ea01a405080431a5603ec04c800319da000402e80e705ae028c23a8d22814702340e581ad016902860218d2b1aae03ec0008d5b03a2021405181fa810b00346a880050eae3acc9798c3b010a0c446a94085801a35443ab8eb325e630ec7568d5b01d2194a02ac00d1aa211f423f8e1b1aa5010e0068d51000a02640008d57008630ec979870b0e8e011402a8d530a0e103404280e7109207246518d22810b02640028d57008601546a9850702ea340c0068d5118764bcc75980e11aae30ec07b80630002034c6a781d9053e0214391817b1a95015600280550149026e26c904280ab13d40028045001a35440218c3b25e61c2c74e8eb301ee018c0008d011ab6176c2e881731a460b5c04681d30e4d01160018ced021e0292021c18700090036002800319da003465d81251aa6355c00a80f1036606c46958d23030e30ec0e387d90e1605d468183910312356a006c043001a00140928d5d00b2000427480af0a12142c6ad85af03da18d4055404389d248a2006c059000213a42da80ae800b015465d8043009e01140028d5109d212a40764005813606ac0028d23001a356c0eb800319da04446ac853f1e7e1cbc39c87470f7206746ab84930b8615d204dc04500aa32ec021804f001a356c0028d231ab2000c6768001015e13a42db8d571aa2124c29f809b0aea15e42aa86d70012340c1d48171035a34aa04dc00319da04443d987b11cfa3a7479f8fa7035a340c0b88d2a808b) (ReplayFast.packedGroup 6 0x1b1c002401380262dfc006832714fd004e1849183001b46c4005c1411701002600486d114fe1b0c56383c921b62dfc6718c0a801342ac18f83c521fa2dfa002c12f1701000e96b8d8e800300040018d5a800300046a8800d1aae00146aa801b09ba32ec02c84d9001234ac1348d23002630ec07b80150b2600c2001c0091a56002c0068d57000a35540098c3b08fa000c676803d01ee01dc38a87af1aba13cc0f281008037004c61d800d08fa000c676803d1aae03dc03b87150f5e00141384001801a11f40018ced002630ec01e807b000633b400a8d590a7e004c61d80051aaa0ffc006803d08fa357401f8d41001234ac00087051cfa10ac26c84df1976461c0d581bd008e3cfa00ac00d002630ec00580051aaa129c6ab80271aa100366ab80051aaa00546a88013001900560018ced002630ec01e800b080a11cc90e8d5709e2357c00a81031ab100560058405002a11cc90e9245001234ac0228175001614346ad8d5709e21854681801b03b6004c61d80f71abe018c0028d550122000c6768d4b20f610441728eb3213a1c9493787c10f3a19d42e185150991006e005850d1ab6340c0ed8013187603dc6af8063000a3554048801b0e163acc3a388991a9e0edc7ee8d228037004c61d80f70006347c67640159aae35740098c3b09460efa009c00b001234ac6ab80131ab2005420284a902e2340c0858082802b004c6ac8d57000a35540018ced1aa2012c1ff849309b614fc215878b0f0235740308578802700240aa400b801234ac00581711aa630ec0a9800319da00f400980051aaa3c346a940139aae354c00a8d5900160024695801302e230ec24780051aaa13ec0048d2b000a35540018ced007a03dc01380771aa21c543d7851909b213742d08cba802b002469581750015004e0048d2b001605d46a98d590aa6356c0048d2b041216bc2e5400b9aa600246958d030026002c2ab81871ab1002e009800b1a0600146aa8d53002a37040048d2b030e00aa00ac00319da043c0028d55080613ec00087910f2a1e7471184c71a02161c97a8d5b1a46353c04a884b076e41ea009cd031aa600146aa800319da30ec01e8015038e004c6e040159876002c6818d530abe155c6ad8d5902a6002469585db03ca000c676803d000a35546a9840309f6355c07b80770e161c54747879b0f5e4b0c32a84c70a3619842c88eb91abd002e681800b1aad004e3ca87991c461c544359278801713640018ced021e00146aa8d53080601a40048d2b0122000426e84db1976354402c85a120aa09a40d58d2303a6002c07b80fd187635340c382c9059635646a58d410aae389c10d8f488017074c0018ced021e354c0048d2b000a3554005873d0e7e1d241d0819d05ae164c6ad81e510ce14446af82df05ca35341648d4a8017074c0018ced1aa6002469592790aae35640c38c3b038e00f403b80d10e1500260018ced000200240e88d5700be03ec65d801b1aa2005426c8dfb035607ec3ab873f0016354c00981048017017c65d801b1aa2000400a84d900b202c40058405089a4aac9224015801600246ab85bf03e6005403280631a0630ec0bc8d590bbe042443440158012355c07d80051aaa13f40e88091000633b40208127004a1c9c39287670e0e1d4c39f8e6f035606b40ff8d230076354c00981c71a06005485b403b80be32ec00d8d5100b2355c20280431a0600ec6af868d1a9a0f942eb82148087000402f8cbb0036354402c80ad056a024c090912f006e08d41db82170552352a020c01b1aa2002c0208d03009e004c2a48d5f05be010c6a640139aae354c02881c7090e004a028c0051aaa100c7598ead1aae03ec0018ced01b600549378c3a809f017c65d801b1aa200246ab80fb03a200043ab81fb03561ffa020c05f1976006c6a880091aae03ec0e880411a9a010c6af803b0e7e1d5c0fd81ff0356175c38783e48077000c676810f00363544005803b0011010e02f8cbb0036354402c82e51a9613b48214041800633b4087801b1aa2002c0048d5701f600146aa84fd03a202441698d5f06fa14743d4873f007734042a48d528037002c02f8cbb0012355c0028d5509fa07440018ced07fe136c0138c3b014e005c02580fb0a321ea43d587890eb210ac0fd813503562144502400b8012355c07d80051aaa13f40018ced08fa01046a9800b1aa2012c1ff84db004e146461d87a909561e244568d58801701046a9847d00be32ec0048d5703a2000c6768001095230ec005803b0035010623e805f197600246ab80fb03a200146aa80010806013c6a880431ab2154c06d87951d5a1d64020404f800a355420180091aae03ec27e84db004e146461d87a9002a3ab406d404388fa017c65d80091aae03ec0e88001095a051c3ab80418f52016c0fd401b835637ea00ac0e90011004e0bc8d58801700f49038eb5204d00260028d55001213cc6ab400980123564005847d1ab6004c6a88f4f0029004e0048d5900a2002e0098d5f0086353c0e78d5b000a3554048800319da00040058c3b007a03cc90380730e221c3c3ac805d0035002e0098d5f0086353c0048d5b03e6000c00080410016013c387807d0035002e0048d591ab600146aa800319da019400580691a06354c6ab80551aa214fc26d805680fb07bc0c8404f9ab6004c6af85110086353c0e780051aaa)) (q (ReplayFast.packedGroup 6 0x18c01c40a180c63b6204dc0631d1102660318c22812f018c665409580c642ca049c063205902460318702811f018c3e5408d80c61c9a00cc0630031022e03186fe810f018c3c940858892096c0368d9281070f9455e40818226030a03ecdbb0c36368a03dc9850cc6260a03bd2ab042101c616085eb0cb501ae50d8925013e263a031c14100d6018c03b87fc80c701dc00b803700c60ec403b807100f60cf46bd86e5234600142b586ad214e3fcc471407ba36220fa03bc3ed00c501ce8de803080e301cc03887e12362018a038c073002e1f7403587db1dda02440478233047a1fac30690eb0fdd01ae03b807100d501de0318071011a0244047807b1faa373c03b889b001e3c9446a857d1f6e228a03dc08d012223442cd88b480ef0234048808f1f7a373c464889b1f6e1b3c371889680e301c42d488e880e301cc04680910116023c2d485ab0fd200147e18fb91b9e00dc47192e31135018e031807080e701dc484807700e623c403bc3ed0b7216bc0468091118a3edc00240739f7a23ec0078dbf121d01c646d808d0122166429488c080d7023404888c50b3622ba031c0630b5e1fd2031c063002e20a2031d15b0b5622a2030c03f141d017e6b88d8707c634c201ac47708f200d4072405d8c7618fc1eb405b802e014202cc017006d015e323821080ab005c4f8404f87923afc1f3830d009d014e1cc827880a3050452b40478bf20d6201fc01b006246c4029803f083201442218259129a45e4582403fa36216bc01f8c0f008e2c6c6bc83be80a301440a08b3715ea48049558211244616bc58d40518832050402889ab129a2bd48c481e322f216ac5824051867e4aac02840538062006c30591b10bde0cfc028c141166e401c10840478cbe48941e0403f817e0f6200dc03100360f5c0078a68803700c402a8831105a249c0238a61149229bc331801b14c604d4877917904c24b7c35386a30832109c20d879f0cae239c37890df0dfe1a5425e81dd13220c2c3bf401b807e29bc0238a61003616ac533401ba44629b400d8a68807f00fc0308a72807f00fc7338a72807f014402a803f00a64b8495586b514da401c537403f924e136401f83ad1322025c177405380a6296202ac5b514d1014e4c886ed0cc629ba028ca610b76011e49380470b6e298a023c135063100ee8268419242e0d42018c0530bda00c455a8011140e01548648a6b065e0d344d78c74806300c40238a6a806342f402881ab07921b1c01d89a510da21bc01840518bda2bf44a3910500a100ee029803b063e2ad202ac141165900ee0238a6b0076014e0298ab500aa29ac02b90c91659015e02a825914d501562f68afd00a62ad40088a07065e43bc4a385b51639014e0238a6b07920f5c43783e507ce0c3400b90db009e281a023c0471639014600b8a06809f0cbc8a090bd1dda38ec28281d11845011e12c90671659010e54e83c915c100fe18d837504ae4ac201ec5251fed00ee8d28c0a806f00dc51e81411ade290a01bc0370282290c01d827d140900ee0028a2913da0a5450a85ad0f4100de0a0833d148500c675f86f307ba0f9a017c66306ed00a611e91c8804f0c6c1e8839307e5009636786e51e4a42241f884a7080a105200ec06b12d1006e36786e28027263c4df83df2099003e2d480270afe16cc018800f0d5a182c020844b0282162c0a88405083215ac01f80290049003e00780131a2a1a72009c0270b6600c42bf800f007e006c3058e35002e18342c580131a7206348978257012e16cc00d814110361da2009c031181d003e0188c0f004e15fc2d980310bde17842c5856b007e006c009800f225e063400b839902820544101803b007a11648818a888027009c0c1816f0b661ad42bf803100863e242f7822d043a00fc014801300c231646d58dbb1b4a366468684fd0abe1dba009c027030604b42bf85b30062162c2b581510a862ddc5c88b450532130c6ce400f804e15fc2d9803100861ad47c485ef045a08742f985f10812162c2b5803f003600bc01b8761028204ac00e8045044a003c157898312de253c00984c3083e370a022c017141d007600e8b05129a4414539401d844a003c00e82ae805f17bc116802f0dc2024c43f800f0fed010e0188c0f0b66007c2f986b5037e0e32020d2810c19009e0148026807f00c42d981490c1a184c35a86ad00a616c47c4403d941e286c51389ed146500ee4b4892512de3bd449c40318052006c7ce4029803600a434b869d043e1444179868521ae0a0c148828f006203541c18589026500a66078031005200ea018c03101b2175201dc3690d2d00a68a385b3037e02cc12590cf0076005c5ab801b21ae4224792825d028200a401881eb03e207bc01e803f252e0e9201fc741032100f600b82930b62063a01dc24b0d3a0c7486786970a223be476981eb03e2435c84482831b9630441e14031a28e211a015c20513dd00a601788090fee242c444835711b9009e03886968037005c00d8696804b150406b401d92d227b44a7401b8bba176400e401583da1e32009c96908ba2532006c13512e1002e5228246801300a45eb4005801a2dec00583b1000a26dc00486e4801b35bc00540058016004c56390c914fe2df4363800516fe198c0098ac70de60d041e29241054646741dd400580262b1c0068a7f000a0eb46b480de800b) (ReplayFast.packedGroup 6 0x16a45e740778c620cfc053901280e72b441f6806d82822b5a030c5ad0031015665283f48083141405140218756418200cc04100c2008400c9209000900660308b95003201544f68010803300642da80190b762d3a02ac021239e0106020806115b101060108041002e0fb401b404180aa025c0204055804246c402a404180da01040308021004a013c5dd406d976a01862da80188083010402ac02107da2a52029c64300210106010906700a601045dd90871391014e0208019176a27242dd80530022052c343802125560e6c33d8db11b66190c5e0405383f20082020c041056a053c00c4041a0ce00860a08041177e0154119806100422f1c18e82cd05461a6c32f91151789008602a8041177e014c0368041177e00845a885fd05aa2f12029c05500e601045df801700ee2b7451c804f153200441198053007d01de02a8073002208cc1a9806080e701cc0208bbf178e19240108b51084201b2039d08700c101b68468bc480ab2f140208bbf00422d4400c8d2500a9018600b8a3900422d440208bbf0032272c11e834b0d4e181421280558b722dda026c23d08a5010600b8041210e2f145e380bb15ba01048438bc7147201340278a98809b01045e2816700ed01069008018804316ec00cc055028201cc5e388d912de01b4010806116a229240208b77026a45e487790e122f64b7c20c804d08361a9c3518233177e00649088775178a0dc496c879f11ce0b8c90a82a8808316c402040998a2a0042030c5b700aa05040398bc712de01b40108b7722f2438404c8bbf005217fc03089ca813301040c58011028201cc5cc896f00da2ddc0a8856d220501ce1f6804080db005c020814107da28e202ac1410082005c1f68a39028201041f680550422003c5df88f5002240dc2d98b5080ab050402083ed00aa2e644b785b116ee04d4870904f046615b4029801080ab050402083ed00422a6402a8615013101560108041001e05045df8a9900aa0842010c021008205041f68adc80bb108c0084041802e00dc039804100da009405591b100ba2a5a055c06d236201cc54a809780aa0262039c02115b101b60a08bbc808301045dd802115b2005c027803680bb1c0485e4041952a0cfc12c805d12de1b440368041070e44bc1de406d80ba2eec1e2896d0cc61bcc362895c80bb096400b8037177a0d0c002813522e6394a020c39b12dd008602e80410d760b44010405da1920082020cbbd068a0084020873b178d01064e5868711ba005c51c802100822efc5e2836f02ce0842020c23d1eae25e41084021802e01740a08a39153200845df920300ba050454c86c700da2f1433183450181008602e814100422d442d98bbc8043050402e8bbd00ba05044b7806d00e6272c00b8a3915320cbc10983ab0b622ddc09a8365069e0044119858901120a84020829d062e00840cf828080e70eac129406d80ba05047308bc680bb3fec2c59209002e00dc4b5805d152901862b28bc480bb441400240598926004202bc14116e101160a08ba2807f18ec02b403d868e2e42018c1411725006e0a0806c802301141f6803f008a006c6b48ab314d2004404c805880372c7c008c01100361b0c30a831f21560bd4894401b8c2a006c1eb82f521fa0f1401882a313a200fc53790db157100c6008861505ea0f5c1dd86b525c200c402e8f5722fe1a4a00dd0870023011401e802507ae00442fc803f002e436c00d403fa362011201ec031007e00f4008804500aa46c44c840558d86178c22c9141097e0f247ed90bd07ce3afc08a86730ce2156404b403f806200f411e804523623bb41f68a68807b004400b898b007a0f5c02e8254807b005c1f080452362447c4ed8e6d0cbe47b434c401180aa004401f8061140200f4018801100e627fc041c5b3006d01ce0228ffb0ad645941df403d80aa004401f804500c228047fd856b20d21ab4305803d077d018602a9209008900fe02280551ff600fc2c589a2807f39840228061006200fc055906880c301741aa4055808a266402a8031002e27c411e91b111c1015602a85f9007e3bb4119860d0d6a401c55c404582820184022404fa1b6013a030c0b707ae01cc03080b500622cdc0f1908480c301842d7894c80e701842dd894c80c302dc1eb88f9166e02dc0398abd016a00c403080b314e60cfc1eb887b222a39e415183bb078a020c37b86f307ce0c3427e86a303ea197411c834a816b02cc1a480b480c301cc55e80b707ae00a4059834900c102ce0398abd016e0f5c55f8b3680e7004450780b9129a02f44d580bf160a01cc2fc8135097e02cc53940bf8b622c92059c011016502f61a28b2481774aac1ba8385042102e62da8b24816f2c942da8b250b622c140078017141e25348bc85b300d902d62fc806081670d7c0304041850a097a012c27d1ad61ac434e83252362009490d90870496082a012c24b0d3a005c8438025067a0ec46b586b10d5a0104306860b052202d40c680b30b7642a41ae83c2816b35ac35891b120160ef2012c69d064a0094843800f1da6480448140b3a10e48043a0401b8036276a04cd141217a14141e4832f07ca0f9c7768e3b01f2074404c40b1973a0fb4057c141042102b60a08acf07da0012055c6ad1825029e1c4824f0461018e07d80a2809f018c027402380c6008a052c0631e91028e03187668073))) (q (q (ReplayFast.packedGroup 6 0xf2c00b8143002601b426c817300e2066404e8525003a3f0c054409d82e6027490a85170a26349c05a81350236028a05ac545069a1a9c3cf409d82e6046406f81291f860d442a28a4925be098404e9017083602d2038c3c502e6004c0368071025203040c691ea80e30f141848071054647ac1e1817f065a43ba059c009002605cc33180bf00da031c03986c50a4a1bc405981030b7e005c06c82fd10a502ae004833f031208cc80381368037198c0044013802e004c01b81730026006c002917901cd004e00980ab00ee033a055c013002e0354007809700360132009c0dd0036005c009817300d604142df85250d8a150409686f501560cfc1e291af11e9004e007809702e6006c00b8453047a01dc00940dd802e036400d807701ba003c08140dd818e013404b401b82e601dc098801b0832005c01b80e7019246f487080dd012d04c6002801b801e10648f485b3003504be09a916a80df01bc0ab816118a901be0378c5882470fe4097914a80ef421c036c12300da025c0048077067e005c33185e5056a04ec73c9115054604cc1dd86a30d8a0f141a58073022a1bdc1f283e7043613f4186817c80ef0024091807700da025c2f2818f02f602da03bc1310012005c03b4131867e048c0368097001217940b9813102661b1405441318246002400b806d012e179409d833f02661a8c36290ef00ad048e036809702e6005c09d8131024a00c482680c50b66048a098c5b1018901b60b8806d028200240b38130828300241a4908700ef064c0cb406da10e0d24004806d067e01dc0a0406d832600240cb806d016d065e0188195815a2afc068419382e604ec0bf8135097e0d341fc818f001105fe04480e4823f0024057811f02fe0aec0db4191869a1a8c13082a307b63ffa044c089009e02fa0c7c6a7065a1a8c099418d854609820c5d08d001104b606c80d7227a01aa059c0ad025a02cc2a0417799e202f2036c06d02ee0fe488b810882ef47840bb406d8202478403640d781ae0f2406c418986120f4a005c051015e002c12a4185802e03620c1cd17001105fe33686c313a247dc379417d83a2197207bc15d01de450407b417b96da1aac294810900e605de55f810682e716d40a485bb01d600242619159008905c600b813a823f0024057811f13a105b60558e58805f00bc378401fa0ea007a015c05d1c6d007e00b85b10b6a0c3c319802b003e00820aec66301d9020e78b800880df05746d8406b827602ec037805119e204ec05d806f00a20c24041806b05820a8c1e283c91ffe035a0a3c0b3201101be09d808300d602e403781b507ce06641e283c92162035a037c037001e025c04180f303e63e742d8812701aa177c03781468023115c008416b88b600420b2c47f00210586244801082bf121c008415d891600420acc4a30021055e248801082ab127c0084153891a00420a8c4830021053e24e8010829b1264008414b88ba004200cc1a7003105262d78018828f16a400c40a580ca029209dc13b210e014209dc13b001200648f08104827716ac004813b012e179406a81050a4a1b14355832d026504ee09d802f028700dc2d4813f0031050680380ae827f35e4082413b801e00da09cd115057e274404b8233026f435c0574133a5b2401447340919c460242093c4210021036e25f80c081a703c477a80f6808f16ac1cf4009808e16c400b80d30266036c1bb812722f2413c20c800923d20cea004c0d30266049c004904e826716d402340418d8a0f941f386f50de603e418281d1008104c695580ae807b050401e40978282025a035c14100d502160a0808480570504015407b828201ea00ec1410039004e0a08012825f0504131412d82824052095c14123dd04a60a08322824f05041b94125828243fa091c14105f504860a08346823f05041b8411d828247fa08dc1410fe504660a08804822b050445e410d828222aa085c141122104260a08bb2820f05045494105828228ca081c14115c504060a08aea81ff05045a240f7828229ea079c141143503c60a08b4c81df050456140ed82822d92075c14116b103a60a0894e81cf05044bb40e58282261206fc1411235036e0a0898281b305044fe40d7828227ba06ac141144d034e0a08b9081a3050454440cf828226fa065c14113b103260a089d2818f05044cf40c582822f62061c141154503060a08996817f050449f40bd8282271a05dc141131d02e60a08924815305044b44089828224e202ac14112b5011e0a08bd680431b1c37983c5004100ee31f8010803f050400b8325005e0c6c023803b012e08f400f803d0b6a438403d40478282276433189d680770504192803d008e0dc42f78017007600ba00fc141064a00f400b802f06e2007c2f7803b008f050419283710cbe489400b802f063604b409a807b21ae097414880c4803f050400b831b064a00bc01e8371012e0154096813500f6081c83c83ab008e02240088165003d02260a0822923de02a2023c12d0ad614fc0cb808902ee08f402340558282025c18d904f00aa06944e9823d075605941a7832f154501560088177084608f48c0402f805e014200fc089040e0eac0c680c5003e0152031c5c500c502de2d58018816b022c3b840b3883e0042055c56d0021025e04b801917c22ea40a685291c022d742d98bce814f3fb40d18010812f) (ReplayFast.packedGroup 6 0x7c6b9802300520084000858b002211e46d48d9f09f6186c8788027000d007e00f8291001731546d8800b029e364c00792448053004c2788d730052044c6c440298046008400082db00ce0074014808f011a1c2c1738d0702f205bc0ba8c5519ea01d46994029803a07640e78d0702ea34ca011c01d01ea03e40c38d32800f008400082db003a02540438007028a02840bc8c548043004c00f828718aa008413d8db10016053c09e8d931b663d147a781131b5e1bbc6c44021801246c414380350015007e004801d20de46c400f81790302061c6838cf51a660734087802300420a2c6b940238012004c00e801f02f2341c0c08cf5021e350c02481871a6607348d8906f0b16000410c80111b52008c6cf8403007202946c480278abe02046d740238012004c000801d003e05e46d891b120de162c81d84791b66044c30c81451539007e00f829c8023002400e8e1b1b3e16146d8806f0046186c0a881790302061c03f8cc30162364c6838cf51a663f9c0b5801109b21d7a011c009003a16147f48e1b1b2605446cf4021801203e46a180491b6200742c28df3006a35b46cf821b05b205441368d931b5200b47f4836b198601e46c4401f801231548d8800b1ade00d200ec0091c2200746d692451b2605346d8401d9b5a367c0a98db0802700241d68009239e007c00984190045004e00480210026001400e909f1ff5007e00480210026001400e8ffb0ad605b42a3805d173500360068004803b007c60c801d00260f8400281350ac1008e00490690d5a182a010d07500110076004801720ea00da00dc06f00163142009d2090011002e037800b1b49003e8378008801705646cf40098062005c013800b0012008407740098012002c01380731a2e00a2005c013016e002c00980210036003c2dc83ef00d6008c005800f003a03aa011c00b001e011200ec00b001e04746bc8df1004600ba00dc021007a006c09f8021003a00f400d800b009e35e40558106807b04240c180ec805f02bc91180088047002c00980091e2e19440698ec305d1007605e81831359002e0b98017005e00c401485c30042002c04189ac801700a404b802f0b86007429485970d8a002c2b48117033237c401e83cd07920f1401f90b1004500fe032823d21ca114c1a5804b07fe0cc4048815a805f007401e83cb079a00c404b80290042004c08a80f1017a02a400b8105047a2924026836d069610a42d883070d520cc408e84bb0b2900a605b8012803b00740138102801705cc0054023804e2db4096400b8062008404b8027002600f4011802f001601cc05f810101de005c06c8807047a02dc1b6868b1af1002e00b8027078a025c00580e50172201c04491f1007d002e04b800b00520104004400b804e0f1406b91f1001500be0138023007a0f1404b80c7017a032c06f83cb079a0f240608017017647c403480af007e118422f802e8047011c01e8021012e004c01180a901d2005c05c823d016e0d2c02691590b86345c199833109be44943a68fea8047008c01080130b6203aa011c0970046049c20c84550026160c89040238d0e00f4034809700a2073c80484f501f6008c0e282e3011e1e940c584f50385014601e8097013e01a40139009231213d420181b5037207540888051047e08dc11e808b00aa0fa40c2405585ba03f41d04051a0120b0c1b68605206203f42f38eb6807b004c01e85b1008900f601e8012808f004c2d880c88083004c07681091a2e02da01ed155016d00be1898239048200bc524809a806301dc013c0130b623984004803116da004c0628663004d00c64bc801d015e002400986c30cda009e02386f0804316dc009401d8b62004a00cc0e11c9d004e00980170032041406a801d003e18cc053401d806e00660098019004e00740b9800501ce44140614019803200740644019803a05cc073803d004208cc11e8097003200c43438135025e1064908811e807b00740224031803a0012010c01d000a05cc87080e7003b004c1a280130c66004c00f80db00260064343801d01a200f4010401d8026007400f8019034605b42d980f10132051a00ec1730026007c02a80a70151006600c8e610025006606285b301da00c40048019012e349400e80170255007607680090062006404b8d250466004c1a283530756021200cc009002e0144018810b00260074057836f003208cc0b98122803b17a417b82a32002042485c83f8803300c40099211083204242928e370a8a007c3fd4013802605cc00c803101ca016c0929179209e10642b581091f9e05b200cc009003a0064077806100e500be18681f707d10066009817300da006408d80df00f602a490a80410d8a349c1e683cb00c61bc200cc01700320024009801d005e057407b80f3026a0642017c01702e6004c036800900ae025c0178061005202f2030c6631af2018202bc0170032002400d807105c208cc2d9805680e305cc009914100e200be03581050b7e1b140174071826a05b40c8810680af438401b4019803a002407f8013024201b402b86c5015a033c184817300aa043400b80d5032a1bcc378813900520f142e182a3012e0dfc00c91ea803b004c004801d015a048403680cf00ae0c2436292150de2001404c85bf05fa0fa200ec0b300260024036801d11ce1b140bb401d816600243319141079a)) (q (ReplayFast.packedGroup 4 0x34002801f030e0a1c1488009005a008400c80150052010401c805e8043001400f8287000200b46c6807d0081007e00d800d000a095c004803508f2007c14f4005804a0034309802d0042106400880250ad638dc0024011804e003c058800b001a00240168ba11516199c02983c91b1e00c46de400d80860094017802d0ad60034013802b00450036021800f004a00bc00b800d00ba004402280b1007642341bb4045874e0092008c025005e010c006805d0022003c2b58e37016200ec1b1800d004a00bc021805d001e15ac71b80b1007642342dd90a712c900360168a9b005a005c01b802d002242f48dc91dd02920032021c02d0022001201cc1611b1d00b60168025800e002c0124031807e3cf200cc0191fe100960188025248a00e40aa815f1b4900e60188025248a36840b08db6804b00e401880251b2a05946d084791eb2143c01f8db4804b00e4018805902be364423c803f02be3644287850d1b09002601280088027004c04040418026010a01fc013022500f68d880088073394c00440319c220022017c58d001100b62c580088053004c5704027802601ca011c01315bd00862c28008803f004c126401d87620022008c1630011002e0668008800f00240668009236200246b780090026007400581791a0e061c69981cd1b62) (q (ReplayFast.packedGroup 2 0x40bc8024800711dc23c803301c605a2000c00b001e00341bd801f004a00140c38287052200440008007002613dc00480150296000c682883905ce024a00ac005046600b400b80188013001400f8287046600b40068009002e00fc79e8015003300dc7768a9c802700b400c80131b7605846d14019804a) (ReplayFast.packedGroup 0 0x7401e8001004a00bc00780030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30690 : (runProg 6 (evenMask 217) (s30690,get4 s30690 0) p30690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z784 u12 12) u48 48),Z5353,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u1 Z1668 1),(R Z6729 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨(R u76 Z182 76),Z4516,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z969,Z5467,Z969,Z969⟩,⟨Z1820,Z6884,Z1820,Z1820⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u71 Z362 71),Z4700,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5668 u117 117),Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R (R Z7165 u104 104) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3322⟩,⟨⟨(R u76 Z587 76),(R Z5051 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,(R Z5772 u48 48),Z1386,Z1386⟩,⟨Z2282,(R Z7728 u116 116),Z2282,Z2282⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z5377,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,(R Z6762 u116 116),Z1724,Z1724⟩,(R Z2635 u179 179)⟩,⟨⟨Z268,Z4577,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5491 u48 48),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1836,Z6900,Z1836,Z1836⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z424 65),(R Z4945 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1224,(R (R Z5689 u48 48) u117 117),Z1224,Z1224⟩,⟨(R Z2056 u48 48),Z7301,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3380⟩,⟨⟨(R u93 Z631 93),Z5248,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u76 Z1432 76),(R (R Z5799 u48 48) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2334,(R Z7750 u28 28),Z2334,Z2334⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4348,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z884,(R Z5400 u48 48),Z884,Z884⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,Z2671⟩,⟨⟨(R u7 Z310 7),(R Z4615 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5602,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1877,(R Z6995 u28 28),Z1877,Z1877⟩,(R u57 Z3022 57)⟩,⟨⟨Z476,Z4992,Z476,Z476⟩,⟨(R u121 Z1276 121),Z5712,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7491 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3427⟩,⟨⟨Z683,(R (R Z5278 u48 48) u107 107),Z683,Z683⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5828 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2412,Z7779,Z2412,Z2412⟩,Z3754⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨Z909,Z5443,Z909,Z909⟩,⟨Z1782,(R Z6858 u104 104),Z1782,Z1782⟩,Z2826⟩,⟨⟨(R u71 Z330 71),(R Z4650 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5633 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z7070,Z1937,Z1937⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z519,(R Z5023 u107 107),Z519,Z519⟩,⟨Z1355,Z5745,Z1355,Z1355⟩,⟨Z2209,(R Z7607 u104 104),Z2209,Z2209⟩,Z3498⟩,⟨⟨(R u71 Z736 71),(R Z5318 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5858 u117 117),Z1606,Z1606⟩,⟨Z2507,(R (R Z7835 u104 104) u116 116),Z2507,Z2507⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4248,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z797 76),Z5358,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2596⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4548,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1001 84),Z5471,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1824,Z6888,Z1824,Z1824⟩,Z2884⟩,⟨⟨(R u71 Z368 71),(R Z4715 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z5673 u48 48) u107 107),Z1197,Z1197⟩,⟨(R u71 Z2018 71),(R Z7253 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328⟩,⟨⟨(R u76 Z591 76),Z5195,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,(R Z5779 u117 117),Z1391,Z1391⟩,⟨(R u76 Z2286 76),(R (R Z7736 u28 28) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5383 u48 48) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1731,Z6771,Z1731,Z1731⟩,Z2656⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨(R Z1044 u29 29),Z5500,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1848,Z6925,Z1848,Z1848⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z431 65),Z4955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1228,(R Z5694 u117 117),Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z7381 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨Z647,Z5255,Z647,Z647⟩,⟨(R u76 Z1436 76),(R Z5805 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R (R Z7754 u28 28) u104 104),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4364,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z5405,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,Z6817,Z1759,Z1759⟩,Z2678⟩,⟨⟨(R u7 Z317 7),Z4627,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5611,Z1105,Z1105⟩,⟨Z1895,(R Z7017 u104 104),Z1895,Z1895⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z480 76),Z4997,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R Z5719 u107 107),Z1288,Z1288⟩,⟨Z2171,(R (R Z7559 u104 104) u116 116),Z2171,Z2171⟩,Z3443⟩,⟨⟨Z705,(R Z5285 u48 48),Z705,Z705⟩,⟨(R u63 Z1560 63),(R Z5838 u48 48),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2431,(R Z7801 u116 116),Z2431,Z2431⟩,Z3794⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4485 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z5447 u48 48),Z928,Z928⟩,⟨Z1791,Z6863,Z1791,Z1791⟩,Z2832⟩,⟨⟨Z334,(R (R Z4659 u48 48) u117 117),Z334,Z334⟩,⟨(R u7 Z1148 7),Z5645,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z7076,Z1957,Z1957⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z545 u107 107),(R Z5027 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5754 u48 48) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2215 u171 171),(R (R Z7625 u104 104) u116 116),(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3505⟩,⟨⟨(R u71 Z745 71),Z5322,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5869 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z7851 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4268,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),Z5363,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1701 65),Z6748,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4562 u48 48),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5478 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1828,Z6892,Z1828,Z1828⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),Z4724,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5677 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2023 71),Z7261,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨(R u76 Z595 76),Z5210,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1423 76),(R Z5784 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2295,(R Z7741 u28 28),Z2295,Z2295⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5387 u107 107),Z859,Z859⟩,⟨Z1739,(R Z6791 u116 116),Z1739,Z1739⟩,(R Z2660 u116 116)⟩,⟨⟨Z296,(R (R Z4596 u48 48) u107 107),Z296,Z296⟩,⟨(R u93 Z1060 93),(R Z5589 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6938,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2957 121)⟩,⟨⟨Z450,Z4960,Z450,Z450⟩,⟨(R u57 Z1244 57),Z5699,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2117 121),(R Z7446 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413⟩,⟨⟨Z657,(R Z5261 u48 48),Z657,Z657⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5812 u107 107) u117 117),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4428,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,Z5410,Z899,Z899⟩,⟨Z1763,(R Z6841 u28 28),Z1763,Z1763⟩,Z2731⟩,⟨⟨(R u71 Z321 71),(R Z4635 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5618 u48 48) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1920 u117 117),(R Z7028 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3048 121)⟩,⟨⟨Z485,(R Z5012 u107 107),Z485,Z485⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5730,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2191,(R Z7589 u28 28),Z2191,Z2191⟩,Z3449⟩,⟨⟨(R u7 Z714 7),(R (R Z5294 u48 48) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1580 93),(R (R Z5843 u48 48) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2451 u127 127),(R (R Z7810 u104 104) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4492,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),Z5451,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1803,(R Z6867 u116 116),Z1803,Z1803⟩,(R u63 Z2842 63)⟩,⟨⟨(R u7 Z338 7),(R Z4667 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),Z5658,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z7122,Z1977,Z1977⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z577 76),(R Z5036 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1373,(R Z5759 u107 107),Z1373,Z1373⟩,⟨Z2250,(R Z7690 u28 28),Z2250,Z2250⟩,Z3521⟩,⟨⟨(R u71 Z751 71),Z5340,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z6716,Z1649,Z1649⟩,(R u121 Z2541 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4288 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z5370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6758,Z1712,Z1712⟩,Z2620⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4568,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5486,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1832,(R Z6896 u104 104),Z1832,Z1832⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4930 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),Z5682,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2052 u48 48),Z7295,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3373⟩,⟨⟨Z599,Z5235,Z599,Z599⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5794 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7746 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨Z873,Z5395,Z873,Z873⟩,⟨Z1749,Z6806,Z1749,Z1749⟩,(R Z2664 u116 116)⟩,⟨⟨(R u7 Z303 7),(R Z4611 u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1079,(R Z5594 u117 117),Z1079,Z1079⟩,⟨Z1871,(R Z6954 u104 104),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z462 u12 12),Z4964,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5705,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2136,(R Z7463 u104 104),Z2136,Z2136⟩,Z3420⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5271,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1490 93),(R (R Z5819 u48 48) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7765 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4448,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z5431,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1768,(R (R Z6846 u28 28) u116 116),Z1768,Z1768⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z326 71),Z4641,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1132 7),(R Z5625 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z7060,Z1924,Z1924⟩,Z3079⟩,⟨⟨Z512,Z5018,Z512,Z512⟩,⟨(R Z1338 u122 122),(R Z5736 u48 48),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2202,(R Z7593 u28 28),Z2202,Z2202⟩,Z3472⟩,⟨⟨(R u7 Z722 7),Z5310,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1585,(R Z5850 u48 48),Z1585,Z1585⟩,⟨(R u110 Z2484 110),(R (R Z7825 u104 104) u116 116),(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4504,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),Z5459,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1816 u107 107),(R Z6875 u104 104),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2858⟩,⟨⟨(R u7 Z342 7),Z4686,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),Z5664,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z7147 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3317⟩,⟨⟨(R u76 Z581 76),Z5044,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,(R Z5768 u48 48),Z1378,Z1378⟩,⟨(R (R Z2268 u12 12) u48 48),Z7698,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,Z3546⟩,⟨⟨(R Z779 u12 12),Z5347,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6720,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2560,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4244,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),(R Z5354 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u1 Z1672 1),Z6730,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4520 u107 107),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z997 84),Z5468,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1821,Z6885,Z1821,Z1821⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4702,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1184,Z5669,Z1184,Z1184⟩,⟨(R u7 Z1996 7),(R Z7217 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3323⟩,⟨⟨(R u76 Z588 76),(R Z5052 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,Z5774,Z1388,Z1388⟩,⟨(R u76 Z2283 76),Z7729,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z828 1),(R Z5378 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1726,Z6764,Z1726,Z1726⟩,Z2651⟩,⟨⟨Z269,Z4579,Z269,Z269⟩,⟨Z1023,(R Z5492 u48 48),Z1023,Z1023⟩,⟨Z1837,Z6920,Z1837,Z1837⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z427 65),(R Z4948 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R Z5690 u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z7322 u28 28),Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u93 Z635 93),(R Z5251 u48 48),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1433,(R (R Z5800 u48 48) u107 107),Z1433,Z1433⟩,⟨Z2336,(R Z7751 u28 28),Z2336,Z2336⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z885 u20 20),(R Z5401 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,(R Z6813 u104 104),Z1755,Z1755⟩,Z2672⟩,⟨⟨(R u7 Z314 7),(R Z4616 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5606,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1879,(R (R Z6996 u28 28) u104 104),Z1879,Z1879⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u76 Z477 76),(R Z4993 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z5714,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z7526 u28 28) u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3428⟩,⟨⟨(R u110 Z685 110),(R Z5279 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5830,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2413 63),Z7797,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4476,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,Z5444,Z910,Z910⟩,⟨Z1787,Z6859,Z1787,Z1787⟩,(R u63 Z2827 63)⟩,⟨⟨(R u71 Z331 71),(R Z4651 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5636 u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7072 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z522 76),(R Z5024 u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1358,(R Z5748 u117 117),Z1358,Z1358⟩,⟨(R Z2210 u171 171),(R Z7613 u104 104),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3500⟩,⟨⟨(R u71 Z739 71),Z5319,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z5860,Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R (R Z7844 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4253,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z799,(R Z5359 u117 117),Z799,Z799⟩,⟨(R u65 Z1695 65),Z6741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4554 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z5474 u48 48) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1825,Z6889,Z1825,Z1825⟩,Z2885⟩,⟨⟨(R Z386 u104 104),(R Z4716 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1198,(R Z5674 u107 107),Z1198,Z1198⟩,⟨(R u71 Z2019 71),(R Z7254 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u76 Z592 76),Z5196,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,Z5780,Z1392,Z1392⟩,⟨(R u76 Z2287 76),(R Z7737 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4308,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z5384 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z6772,Z1734,Z1734⟩,Z2657⟩,⟨⟨Z293,Z4584,Z293,Z293⟩,⟨Z1046,Z5501,Z1046,Z1046⟩,⟨Z1853,Z6926,Z1853,Z1853⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z436,Z4956,Z436,Z436⟩,⟨Z1232,Z5695,Z1232,Z1232⟩,⟨(R u57 Z2099 57),(R Z7413 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨Z652,Z5256,Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5808 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),Z5406,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1760,Z6818,Z1760,Z1760⟩,Z2680⟩,⟨⟨(R u71 Z318 71),Z4628,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5612,Z1114,Z1114⟩,⟨Z1897,(R Z7020 u116 116),Z1897,Z1897⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z481 76),Z4999,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5722 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2173 110),(R Z7568 u28 28),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3445⟩,⟨⟨(R u7 Z707 7),Z5290,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1562 63),(R (R Z5839 u48 48) u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7803 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4486 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z5448,Z935,Z935⟩,⟨Z1792,(R Z6864 u104 104),Z1792,Z1792⟩,(R u63 Z2834 63)⟩,⟨⟨(R u7 Z335 7),(R Z4664 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5650,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u110 Z1959 110),Z7081,(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z573 76),(R Z5029 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z5755 u107 107),Z1369,Z1369⟩,⟨Z2242,Z7636,Z2242,Z2242⟩,Z3506⟩,⟨⟨(R u71 Z746 71),(R Z5323 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,Z6713,Z1637,Z1637⟩,(R u57 Z2524 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4272,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z803 76),(R Z5364 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1703 65),Z6752,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4563 u48 48),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5479 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,Z6893,Z1829,Z1829⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z395 1),Z4922,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1207 u20 20),(R Z5678 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2033,(R Z7273 u104 104),Z2033,Z2033⟩,Z3357⟩,⟨⟨(R u76 Z596 76),Z5212,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 Z1425 84),Z5786,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2310,(R (R Z7743 u28 28) u104 104),Z2310,Z2310⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z5388 u107 107),Z864,Z864⟩,⟨Z1741,Z6794,Z1741,Z1741⟩,(R Z2661 u116 116)⟩,⟨⟨Z297,(R Z4602 u107 107),Z297,Z297⟩,⟨(R Z1072 u117 117),(R Z5591 u48 48),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1868 u116 116),Z6939,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨Z457,Z4961,Z457,Z457⟩,⟨(R u57 Z1245 57),Z5700,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2119 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415⟩,⟨⟨Z663,Z5266,Z663,Z663⟩,⟨(R u93 Z1484 93),(R Z5814 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7762 u28 28) u104 104),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4440,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z5412 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1764,(R Z6842 u28 28),Z1764,Z1764⟩,Z2735⟩,⟨⟨(R u71 Z322 71),(R Z4636 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5619 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1921 u117 117),(R (R Z7029 u104 104) u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨Z486,(R Z5014 u48 48),Z486,Z486⟩,⟨Z1322,(R Z5732 u48 48),Z1322,Z1322⟩,⟨Z2194,(R Z7590 u28 28),Z2194,Z2194⟩,Z3469⟩,⟨⟨(R u7 Z716 7),(R Z5296 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1581 93),(R Z5844 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7813 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4494,Z141,Z141⟩,⟨(R Z942 u20 20),Z5452,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1813 u107 107),Z6868,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u63 Z2843 63)⟩,⟨⟨(R u7 Z339 7),(R Z4668 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5660,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z7127,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z578 76),(R Z5037 u48 48),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,(R Z5761 u48 48),Z1375,Z1375⟩,⟨Z2256,(R (R Z7692 u28 28) u104 104),Z2256,Z2256⟩,Z3522⟩,⟨⟨Z758,Z5342,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),Z6717,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2542 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z5371,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R Z6759 u104 104),Z1717,Z1717⟩,Z2623⟩,⟨⟨Z247,Z4571,Z247,Z247⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5488 u48 48),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1833,Z6897,Z1833,Z1833⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R u65 Z418 65),Z4935,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1219 84),Z5685,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2053,(R Z7297 u28 28),Z2053,Z2053⟩,Z3375⟩,⟨⟨(R Z620 u29 29),Z5237,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1429 84),(R (R Z5796 u48 48) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7747 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4341 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,(R Z5397 u48 48),Z881,Z881⟩,⟨Z1750,(R Z6808 u28 28),Z1750,Z1750⟩,Z2667⟩,⟨⟨(R u7 Z304 7),(R Z4612 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5595,Z1082,Z1082⟩,⟨Z1873,(R Z6961 u28 28),Z1873,Z1873⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u76 Z467 76),(R Z4984 u48 48),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5708 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,(R Z7469 u104 104),Z2140,Z2140⟩,Z3422⟩,⟨⟨Z679,Z5272,Z679,Z679⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5820 u48 48),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R (R Z7766 u28 28) u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z5432,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1770,(R Z6847 u28 28),Z1770,Z1770⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z327 71),Z4643,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1135 7),Z5626,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z7061,Z1925,Z1925⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z514 u12 12),Z5019,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5738,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2204,(R Z7594 u28 28),Z2204,Z2204⟩,Z3475⟩,⟨⟨(R u7 Z723 7),Z5315,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1590 93),Z5854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2487,(R Z7828 u116 116),Z2487,Z2487⟩,Z4055⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4505,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z952 84),Z5462,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1817 u107 107),(R (R Z6876 u104 104) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R u7 Z343 7),Z4687,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5665 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),(R Z7153 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3318⟩,⟨⟨(R u76 Z582 76),Z5045,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1379,(R Z5769 u48 48),Z1379,Z1379⟩,⟨Z2279,(R Z7713 u104 104),Z2279,Z2279⟩,Z3547⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5348 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1659,(R Z6721 u28 28),Z1659,Z1659⟩,Z2564,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4245,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z791 76),(R Z5356 u48 48),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1689 65),Z6731,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u76 Z185 76),(R Z4540 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u84 Z998 84),(R Z5469 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1822,Z6886,Z1822,Z1822⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u71 Z365 71),Z4704,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z5670,Z1191,Z1191⟩,⟨(R u7 Z1997 7),(R Z7250 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325⟩,⟨⟨(R u76 Z589 76),Z5054,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z5776,Z1389,Z1389⟩,⟨(R u76 Z2284 76),(R Z7733 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z5379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6766,Z1729,Z1729⟩,Z2652⟩,⟨⟨Z270,Z4580,Z270,Z270⟩,⟨Z1027,Z5494,Z1027,Z1027⟩,⟨Z1838,(R Z6922 u28 28),Z1838,Z1838⟩,(R u57 Z2945 57)⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5691 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z7372 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨(R u93 Z641 93),Z5252,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5802 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2339,(R (R Z7752 u28 28) u116 116),Z2339,Z2339⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4360,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z887 u20 20),Z5403,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,Z6814,Z1757,Z1757⟩,Z2674⟩,⟨⟨(R u7 Z315 7),(R Z4623 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5608 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1893,(R (R Z6999 u28 28) u116 116),Z1893,Z1893⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z478 76),(R Z4995 u48 48),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5715,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7529 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3430⟩,⟨⟨Z689,(R Z5282 u107 107),Z689,Z689⟩,⟨Z1553,(R Z5833 u117 117),Z1553,Z1553⟩,⟨(R u63 Z2418 63),(R Z7798 u104 104),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R Z5445 u107 107),Z915,Z915⟩,⟨Z1788,Z6860,Z1788,Z1788⟩,Z2829⟩,⟨⟨(R u71 Z332 71),(R Z4654 u48 48),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1145 7),Z5638,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7074,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨(R u76 Z525 76),(R (R Z5025 u107 107) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5750,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2212 u171 171),(R Z7618 u104 104),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3501⟩,⟨⟨(R u71 Z740 71),(R Z5320 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5864 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z7845 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4255,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5360,Z800,Z800⟩,⟨(R u65 Z1698 65),(R Z6743 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4560,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5475 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1826,Z6890,Z1826,Z1826⟩,Z2888⟩,⟨⟨Z387,Z4722,Z387,Z387⟩,⟨Z1202,(R Z5675 u107 107),Z1202,Z1202⟩,⟨(R u71 Z2021 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u76 Z593 76),(R Z5204 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1421,Z5781,Z1421,Z1421⟩,⟨(R u76 Z2288 76),(R Z7738 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4321,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z5385 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z6786,Z1735,Z1735⟩,Z2658⟩,⟨⟨Z294,(R (R Z4594 u48 48) u107 107),Z294,Z294⟩,⟨(R Z1049 u29 29),Z5506,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1859,Z6934,Z1859,Z1859⟩,(R u121 Z2955 121)⟩,⟨⟨Z440,(R Z4957 u107 107),Z440,Z440⟩,⟨Z1235,Z5696,Z1235,Z1235⟩,⟨(R u57 Z2100 57),(R Z7418 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390⟩,⟨⟨Z653,Z5258,Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z5809 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R (R Z7759 u28 28) u104 104),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4423,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,(R Z5408 u117 117),Z895,Z895⟩,⟨Z1761,Z6823,Z1761,Z1761⟩,Z2683⟩,⟨⟨(R u71 Z319 71),Z4631,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5614,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1902,(R Z7022 u104 104),Z1902,Z1902⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z482 76),Z5000,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,(R Z7578 u28 28),Z2177,Z2177⟩,Z3446⟩,⟨⟨(R u7 Z710 7),(R Z5292 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1563 63),(R Z5840 u48 48),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2449 u107 107),(R Z7808 u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4489,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),Z5449,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,Z6865,Z1794,Z1794⟩,(R u63 Z2836 63)⟩,⟨⟨(R u7 Z336 7),(R Z4665 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5654 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u110 Z1968 110),(R Z7097 u28 28),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u76 Z574 76),(R Z5032 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1370,(R (R Z5757 u107 107) u117 117),Z1370,Z1370⟩,⟨Z2244,(R (R Z7647 u28 28) u104 104),Z2244,Z2244⟩,Z3517⟩,⟨⟨(R u71 Z748 71),Z5324,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1638,Z6714,Z1638,Z1638⟩,(R u57 Z2525 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4284,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R Z5366 u48 48),Z808,Z808⟩,⟨(R u65 Z1704 65),Z6756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4564 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R Z5481 u48 48),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1830,Z6894,Z1830,Z1830⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z396 1),Z4924,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1212,(R Z5680 u48 48),Z1212,Z1212⟩,⟨Z2042,(R Z7276 u116 116),Z2042,Z2042⟩,Z3359⟩,⟨⟨(R u76 Z597 76),(R Z5215 u48 48),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1426 76),(R (R Z5789 u48 48) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7744 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4329,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,(R Z5390 u48 48),Z869,Z869⟩,⟨Z1744,Z6795,Z1744,Z1744⟩,(R Z2662 u116 116)⟩,⟨⟨Z298,(R (R Z4607 u107 107) u117 117),Z298,Z298⟩,⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R (R Z1869 u104 104) u116 116),Z6940,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨Z459,(R Z4962 u117 117),Z459,Z459⟩,⟨(R Z1256 u29 29),(R Z5702 u117 117),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u121 Z2126 121),(R Z7449 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3417⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5268 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1485 93),(R Z5817 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7763 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4442 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z5413 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,(R (R Z6843 u28 28) u104 104),Z1765,Z1765⟩,Z2738⟩,⟨⟨(R u71 Z324 71),Z4639,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5622 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1922 u117 117),Z7056,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨Z491,Z5015,Z491,Z491⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5733 u48 48),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2196,(R Z7591 u28 28),Z2196,Z2196⟩,Z3470⟩,⟨⟨(R u7 Z719 7),Z5305,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1582 93),(R Z5845 u48 48),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7823 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4496,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z943,Z5454,Z943,Z943⟩,⟨Z1814,(R Z6869 u104 104),Z1814,Z1814⟩,Z2848⟩,⟨⟨(R u7 Z340 7),Z4676,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5661,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z579 76),(R Z5039 u48 48),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1376,Z5765,Z1376,Z1376⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7693 u28 28),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3524⟩,⟨⟨Z761,(R Z5343 u107 107),Z761,Z761⟩,⟨(R (R Z1655 u94 94) u128 128),Z6718,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u121 Z2547 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4296,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5375 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z6760,Z1718,Z1718⟩,Z2630⟩,⟨⟨Z265,Z4572,Z265,Z265⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5489 u48 48),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,Z6898,Z1834,Z1834⟩,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4937,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),(R Z5687 u48 48),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2054 u48 48),Z7299,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3376⟩,⟨⟨Z621,(R Z5240 u48 48),Z621,Z621⟩,⟨(R u76 Z1430 76),(R (R Z5797 u48 48) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u110 Z2325 110),(R Z7748 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4342 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z5398 u48 48),Z882,Z882⟩,⟨Z1751,Z6810,Z1751,Z1751⟩,Z2668⟩,⟨⟨(R u7 Z306 7),(R Z4613 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,Z5596,Z1088,Z1088⟩,⟨Z1874,Z6976,Z1874,Z1874⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z469 76),Z4985,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R Z5710 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R Z7472 u116 116),Z2145,Z2145⟩,Z3424⟩,⟨⟨Z680,Z5274,Z680,Z680⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5821 u48 48),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u110 Z2396 110),(R (R Z7768 u28 28) u116 116),(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4460,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),Z5433,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z6849,Z1773,Z1773⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z328 71),Z4644,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z5630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z7062,Z1928,Z1928⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z515 u12 12),(R Z5021 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5741,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2206,(R (R Z7595 u28 28) u116 116),Z2206,Z2206⟩,Z3491⟩,⟨⟨(R u7 Z725 7),Z5316,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1591 93),Z5855,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u110 Z2493 110),(R Z7830 u116 116),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z4059⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4506,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z958,(R Z5464 u107 107),Z958,Z958⟩,⟨Z1818,(R Z6879 u116 116),Z1818,Z1818⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),Z5666,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),(R Z7156 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3319⟩,⟨⟨(R u76 Z583 76),Z5048,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,(R (R Z5770 u48 48) u117 117),Z1384,Z1384⟩,⟨Z2280,(R Z7723 u104 104),Z2280,Z2280⟩,Z3550⟩,⟨⟨(R Z782 u48 48),Z5350,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u1 Z1663 1),Z6724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2570,(R Z4227 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4246,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z5357,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1692 65),Z6732,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R u84 Z186 84),Z4544,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z999 84),Z5470,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1823,Z6887,Z1823,Z1823⟩,Z2878⟩,⟨⟨(R u71 Z366 71),(R Z4712 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,(R Z5672 u107 107),Z1196,Z1196⟩,⟨(R u71 Z2016 71),(R (R Z7252 u28 28) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R u76 Z590 76),Z5193,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,Z5777,Z1390,Z1390⟩,⟨Z2285,(R Z7734 u28 28),Z2285,Z2285⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z5380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1730,Z6767,Z1730,Z1730⟩,Z2655⟩,⟨⟨Z271,Z4582,Z271,Z271⟩,⟨Z1030,Z5496,Z1030,Z1030⟩,⟨Z1846,Z6924,Z1846,Z1846⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z430 65),Z4954,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5693,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R Z7378 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨(R u93 Z644 93),Z5253,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1435 84),(R Z5804 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2347 u125 125),(R Z7753 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4362,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R Z5404 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,Z6815,Z1758,Z1758⟩,Z2677⟩,⟨⟨(R u7 Z316 7),(R Z4624 u48 48),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,(R Z5610 u48 48),Z1103,Z1103⟩,⟨Z1894,(R Z7000 u28 28),Z1894,Z1894⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u76 Z479 76),Z4996,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5718 u48 48) u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7547 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R Z699 u94 94),(R Z5283 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1558,Z5835,Z1558,Z1558⟩,⟨(R Z2423 u48 48),Z7799,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4484,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5446,Z917,Z917⟩,⟨Z1790,(R Z6861 u116 116),Z1790,Z1790⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z333 71),(R Z4655 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1146 7),(R Z5639 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7075,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z531,(R Z5026 u107 107),Z531,Z531⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5753 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2213 u171 171),(R Z7624 u104 104),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3503⟩,⟨⟨(R u71 Z742 71),Z5321,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5866,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2516 57),(R (R Z7846 u104 104) u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4266,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z5361,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1700 65),(R Z6746 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4561 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5476 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,(R Z6891 u28 28),Z1827,Z1827⟩,Z2897⟩,⟨⟨(R u1 Z389 1),Z4723,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R (R Z5676 u107 107) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2022 71),(R Z7256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨(R u76 Z594 76),Z5206,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1422 84),(R Z5783 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2289 u107 107),(R (R Z7739 u28 28) u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5386 u107 107) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1736,(R Z6788 u104 104),Z1736,Z1736⟩,Z2659⟩,⟨⟨Z295,(R (R Z4595 u48 48) u107 107),Z295,Z295⟩,⟨(R u93 Z1054 93),Z5588,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6936 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2956 121)⟩,⟨⟨Z446,(R Z4959 u48 48),Z446,Z446⟩,⟨(R u57 Z1239 57),(R Z5698 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2102 57),Z7437,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3412⟩,⟨⟨Z654,(R Z5259 u107 107),Z654,Z654⟩,⟨(R u76 Z1439 76),(R (R Z5811 u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z7760 u28 28) u104 104),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4424,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,Z5409,Z897,Z897⟩,⟨Z1762,Z6826,Z1762,Z1762⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z320 71),Z4632,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1125 u118 118),Z5615,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,(R Z7025 u116 116),Z1919,Z1919⟩,(R u121 Z3046 121)⟩,⟨⟨Z483,Z5010,Z483,Z483⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5725 u48 48),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2186 u122 122),(R Z7588 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3447⟩,⟨⟨(R u7 Z713 7),(R Z5293 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1571 63),(R Z5841 u48 48),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7809 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z5450 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1797,Z6866,Z1797,Z1797⟩,(R u63 Z2839 63)⟩,⟨⟨(R u7 Z337 7),(R Z4666 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5656 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7107,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z576 76),Z5034,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1372,(R Z5758 u107 107),Z1372,Z1372⟩,⟨Z2245,(R Z7668 u104 104),Z2245,Z2245⟩,Z3519⟩,⟨⟨(R u71 Z749 71),Z5325,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1640,Z6715,Z1640,Z1640⟩,(R u121 Z2535 121),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4286 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z5369 u117 117),Z811,Z811⟩,⟨Z1706,Z6757,Z1706,Z1706⟩,Z2619⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4567,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z5482,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z6895,Z1831,Z1831⟩,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4927,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1213 84),Z5681,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2046,(R (R Z7285 u104 104) u116 116),Z2046,Z2046⟩,Z3372⟩,⟨⟨(R u76 Z598 76),Z5220,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1427,(R Z5793 u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7745 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4331,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z871,(R Z5393 u117 117),Z871,Z871⟩,⟨Z1746,Z6803,Z1746,Z1746⟩,(R Z2663 u116 116)⟩,⟨⟨(R u7 Z302 7),(R (R Z4608 u107 107) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,Z5593,Z1077,Z1077⟩,⟨(R (R Z1870 u104 104) u116 116),Z6951,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z461 u12 12),Z4963,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5703 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z7452 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3418⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5270 u48 48),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u93 Z1487 93),(R Z5818 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7764 u28 28) u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4443 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z5415,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1767,(R Z6845 u28 28),Z1767,Z1767⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u71 Z325 71),Z4640,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1129,(R Z5623 u107 107),Z1129,Z1129⟩,⟨(R Z1923 u117 117),(R Z7058 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3071⟩,⟨⟨Z493,Z5016,Z493,Z493⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5734 u48 48) u117 117),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2198,(R (R Z7592 u28 28) u104 104),Z2198,Z2198⟩,Z3471⟩,⟨⟨(R u7 Z720 7),(R Z5308 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R (R Z5848 u48 48) u117 117),Z1584,Z1584⟩,⟨(R u110 Z2481 110),(R Z7824 u104 104),(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4500 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z947 84),(R Z5457 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1815 u107 107),(R Z6874 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2857⟩,⟨⟨(R u7 Z341 7),Z4684,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5663 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z7146,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z580 76),(R Z5040 u48 48),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,Z5766,Z1377,Z1377⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7696 u28 28),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3545⟩,⟨⟨Z772,(R Z5345 u48 48),Z772,Z772⟩,⟨(R Z1657 u128 128),Z6719,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2548 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4300 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z5376,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,Z6761,Z1723,Z1723⟩,Z2632⟩,⟨⟨Z267,(R Z4576 u117 117),Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5490 u48 48) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1835,(R Z6899 u116 116),Z1835,Z1835⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),Z4939,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1223,(R Z5688 u48 48),Z1223,Z1223⟩,⟨(R Z2055 u48 48),Z7300,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3378⟩,⟨⟨(R Z625 u29 29),Z5245,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1431 84),(R (R (R Z5798 u48 48) u107 107) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R (R Z7749 u28 28) u104 104),Z2332,Z2332⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4343 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z5399 u48 48) u117 117),Z883,Z883⟩,⟨Z1752,Z6811,Z1752,Z1752⟩,Z2669⟩,⟨⟨(R u7 Z309 7),(R Z4614 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5601 u48 48),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1876,Z6986,Z1876,Z1876⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z470 76),Z4989,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5711,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2151,(R (R Z7481 u104 104) u116 116),Z2151,Z2151⟩,Z3425⟩,⟨⟨(R u110 Z682 110),Z5275,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5826,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2401,(R Z7777 u104 104),Z2401,Z2401⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4472,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,(R Z5436 u48 48),Z908,Z908⟩,⟨Z1779,Z6856,Z1779,Z1779⟩,Z2825⟩,⟨⟨(R u71 Z329 71),(R Z4649 u48 48),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5632 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z7067,Z1931,Z1931⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z518 u12 12),(R (R Z5022 u48 48) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,(R Z5743 u117 117),Z1341,Z1341⟩,⟨Z2207,(R Z7596 u28 28),Z2207,Z2207⟩,Z3495⟩,⟨⟨(R u71 Z733 71),Z5317,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1604 u127 127),(R Z5857 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7832 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4060⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4508,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z961,(R Z5466 u48 48),Z961,Z961⟩,⟨Z1819,(R Z6881 u116 116),Z1819,Z1819⟩,(R Z2874 u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5667,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z7158 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨(R u76 Z585 76),Z5049,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1385,(R Z5771 u48 48),Z1385,Z1385⟩,⟨(R u76 Z2281 76),(R (R Z7725 u104 104) u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3551⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5352,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1666 1),(R Z6726 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2576,Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30690 ok30690)
