import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s21981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015860944044056) (lf 90117) (lf 90117)) (node (lf 15503581351) (lf 139654083772502) (lf 15503581351) (lf 15503581351)) (node (lf 936861435992506508) (lf 7969903254934091546656) (lf 936861435992506508) (lf 936861435992506508)) (lf 3309873)) (node (node (lf 1400971) (lf 131951865233436) (lf 1400971) (lf 1400971)) (node (lf 62126769446929) (lf 91270202834976) (lf 62126769446929) (lf 62126769446929)) (lf 16711950553) (lf 3539321)) (node (node (lf 29139004497941) (lf 8486529193584326639668) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526453) (lf 909801898499457032) (lf 12953526453) (lf 12953526453)) (lf 131407143297191) (lf 1026920779659116598)) (node (node (lf 4228128799) (lf 2080954) (lf 4228128799) (lf 4228128799)) (node (lf 1459221259950268420) (lf 7969714098252183502870) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 25233924184) (lf 1080990363466727526))) (node (node (node (lf 1335431) (lf 7084324429206577840156) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 139654084640880) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972615) (lf 936839988938145830) (lf 14966972615) (lf 14966972615)) (lf 3440961)) (node (node (lf 647185) (lf 9150449846254446313516) (lf 647185) (lf 647185)) (node (lf 132504104607889) (lf 5682227753418909384712) (lf 132504104607889) (lf 132504104607889)) (lf 140202833862875) (lf 105562176487448)) (node (node (lf 84023517546408279781031942) (lf 9150449851752004452406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179870104207390) (lf 6051225687487578062860) (lf 1432179870104207390) (lf 1432179870104207390)) (lf 1679533) (lf 1523851)) (node (node (lf 106113677893777) (lf 8486529200181396406336) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106338197510) (lf 855785094336987158) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3162371) (lf 1080949679992307736))) (node (node (node (lf 9463472261) (lf 1080966175620202524) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 1144040764490956900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 972886383511928902) (lf 14027432081) (lf 14027432081)) (lf 3293521)) (node (node (lf 5435957261) (lf 9150620983040286703660) (lf 5435957261) (lf 5435957261)) (node (lf 169328347742228) (lf 6493929528659879837704) (lf 169328347742228) (lf 169328347742228)) (lf 123710025113761) (lf 1035913685262712860)) (node (node (lf 10330573015638421454856) (lf 17047142454) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1144019321196298414) (lf 882782499758440460) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 9372026984762097385646) (lf 126452897726550)) (node (node (lf 15235063971) (lf 1117012568046501964) (lf 15235063971) (lf 15235063971)) (node (lf 972891882010476680) (lf 8781541974282720559126) (lf 972891882010476680) (lf 972891882010476680)) (lf 3244301) (lf 1080962874132037656))) (node (node (node (lf 1237127) (lf 1080983767806246940) (lf 1237127) (lf 1237127)) (node (lf 3154468903) (lf 87970057289736) (lf 3154468903) (lf 3154468903)) (node (lf 14497235140) (lf 936857581124190278) (lf 14497235140) (lf 14497235140)) (lf 3539301)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 720650714149552136) (lf 105015642841255) (lf 105015642841255)) (lf 195720049893412) (lf 119858848129076)) (node (node (lf 15944730714125) (lf 1786042) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 8191075026037589147668) (lf 1597507) (lf 1597507)) (lf 2023635) (lf 15033491552)) (node (node (lf 11611185285) (lf 15033172054) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 7969741125347505913888) (lf 44535388921869) (lf 44535388921869)) (lf 3391773) (lf 13690830872)))) (node (node (node (node (lf 286731) (lf 1080989262411497496) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 1035953273251348580) (lf 12416508069) (lf 12416508069)) (node (lf 7449747535) (lf 765702103586127908) (lf 7449747535) (lf 7449747535)) (lf 3424565)) (node (node (lf 80999653353768227677749252) (lf 1144046257217339420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 10738270240) (lf 11879702701) (lf 11879702701)) (lf 122610245066907) (lf 3383707)) (node (node (lf 12147925139) (lf 1144039661758087220) (lf 12147925139) (lf 12147925139)) (node (lf 1116998273120780468) (lf 7231790286609372577804) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1108012517094375590) (lf 12214255627)) (node (node (lf 6375858207) (lf 112163071557696) (lf 6375858207) (lf 6375858207)) (node (lf 13758931139) (lf 828752501456273430) (lf 13758931139) (lf 13758931139)) (lf 16712122552) (lf 16107044875))) (node (node (node (lf 1597579) (lf 1144008873821437980) (lf 1597579) (lf 1597579)) (node (lf 1342097980609806346) (lf 8855464099248444571744) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1712209) (lf 101166479114282) (lf 1712209) (lf 1712209)) (lf 3342661)) (node (node (lf 1187975) (lf 1116987273641639980) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 7674476113383164837896) (lf 12148170915) (lf 12148170915)) (lf 139653010940122) (lf 126452897726488)) (node (node (lf 18143619768341) (lf 1026940574022533174) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 7231844329804901122060) (lf 106115691405487) (lf 106115691405487)) (lf 13503521126143398363182) (lf 17047175303)) (node (node (lf 105563922071696) (lf 1144039662563393600) (lf 105563922071696) (lf 105563922071696)) (node (lf 1035941177349128326) (lf 972878684648833046) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3318163) (lf 94563771711512))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 9150666049822886068324) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948497) (lf 114361558171728) (lf 16174948497) (lf 16174948497)) (lf 3293535)) (node (node (lf 3288604689) (lf 1144046258291081260) (lf 3288604689) (lf 3288604689)) (node (lf 101716973625493) (lf 7969669054559328321544) (lf 101716973625493) (lf 101716973625493)) (lf 123709957996704) (lf 139648446816284)) (node (node (lf 1270031589404983306) (lf 1035933479894564928) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 175926223028256) (lf 6493929535256949604372) (lf 175926223028256) (lf 175926223028256)) (lf 62129856716849) (lf 1138774)) (node (node (lf 12013887651) (lf 8855464088253328293964) (lf 12013887651) (lf 12013887651)) (node (lf 118761216049288) (lf 936831192845123606) (lf 118761216049288) (lf 118761216049288)) (lf 3260687) (lf 1523736))) (node (node (node (lf 9739988966106397196292) (lf 123155772080156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 12349177868) (lf 11879702695) (lf 11879702695)) (node (lf 14497120404) (lf 1071975465952804952) (lf 14497120404) (lf 14497120404)) (lf 3309935)) (node (node (lf 10134659219) (lf 1144026467618357300) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 7969786148149640167432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 125909249589412) (lf 12080701492)) (node (node (lf 1279038238836817932) (lf 15033909344) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 972878684514615316) (lf 13624713411) (lf 13624713411)) (lf 1728691) (lf 15301640199)) (node (node (lf 15369281669) (lf 1035953265466703958) (lf 15369281669) (lf 15369281669)) (node (lf 1495239061920104460) (lf 765699904562872352) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3178785) (lf 704536)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080990361923141656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 139653279334500) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 936838889426518052) (lf 7449862223) (lf 7449862223)) (lf 3359031)) (node (node (lf 95118293049477) (lf 9150404810258172526636) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 12349423658) (lf 132504104607919) (lf 132504104607919)) (lf 122060489179290) (lf 12483354635)) (node (node (lf 12147925125) (lf 1144040761269731380) (lf 12147925125) (lf 12147925125)) (node (lf 104466155454634) (lf 5903633720499123699724) (lf 104466155454634) (lf 104466155454634)) (lf 66528037642343) (lf 139650191646774)) (node (node (lf 35736342732825) (lf 1026940574693621824) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613957) (lf 738672809240461334) (lf 1613957) (lf 1613957)) (lf 140204310388927) (lf 1117024658043895920))) (node (node (node (lf 7158066364012550996100) (lf 8486313007608072929308) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 8855473106447699329120) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540220432) (lf 101166881767472) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293511)) (node (node (lf 1695883) (lf 1117012565899018284) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 6493920521460625080328) (lf 12282388627) (lf 12282388627)) (lf 53332689952801) (lf 131950455947288)) (node (node (lf 48930482233367) (lf 125356540198966) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117039) (lf 738667311682322444) (lf 140200686117039) (lf 140200686117039)) (lf 140203907735759) (lf 12886007872)) (node (node (lf 123158188531856) (lf 131954281152576) (lf 123158188531856) (lf 123158188531856)) (node (lf 14564335815) (lf 855766399552307222) (lf 14564335815) (lf 14564335815)) (lf 3514795) (lf 1116987273641295896))) (node (node (node (lf 13221798021) (lf 8412634117704157593628) (lf 13221798021) (lf 13221798021)) (node (lf 11879686285) (lf 17047535718) (lf 11879686285) (lf 11879686285)) (node (lf 1728707) (lf 122058139566174) (lf 1728707) (lf 1728707)) (lf 3473761)) (node (node (lf 10805715085) (lf 918836590645182516) (lf 10805715085) (lf 10805715085)) (node (lf 101167217803412) (lf 5903651732698609958920) (lf 101167217803412) (lf 101167217803412)) (lf 15369789635) (lf 11543085067)) (node (node (lf 120409073868947) (lf 119860459159628) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389089) (lf 6051225691885624573972) (lf 106115691389089) (lf 106115691389089)) (lf 1657386792661942320) (lf 125358956404836)) (node (node (lf 55528894341157) (lf 9150621000632472748108) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1071939182069088278) (lf 120410282221763) (lf 120410282221763)) (lf 3277079) (lf 1035933474257109016))) (node (node (node (lf 1122437) (lf 125354795368476) (lf 1122437) (lf 1122437)) (node (lf 12819226795) (lf 91269531746326) (lf 12819226795) (lf 12819226795)) (lf 1540282755513507862) (lf 3506545)) (node (node (lf 10403111059) (lf 1116991671688151092) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 972878683709308936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731273252903) (lf 1080962874132037643)) (node (node (lf 86322065875085) (lf 1080989267377651812) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 891794097059708948) (lf 14161600707) (lf 14161600707)) (lf 16712130743) (lf 1117018060974129252)) (node (node (lf 56628540203047) (lf 139653278367830) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027432139) (lf 891813892027105312) (lf 14027432139) (lf 14027432139)) (lf 3309863) (lf 125358956118040)))) (node (node (node (node (lf 1335429) (lf 2080792) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 16107913328) (lf 12416589961) (lf 12416589961)) (node (lf 16040730831) (lf 999900283486847014) (lf 16040730831) (lf 16040730831)) (lf 3277119)) (node (node (lf 7526974222789667537028) (lf 12483657772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766673) (lf 14497022040) (lf 106114751766673) (lf 106114751766673)) (lf 53332690001999) (lf 94567060045848)) (node (node (lf 30238650343447) (lf 9150666023434607001652) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 7305586270103599759372) (lf 855786745484361882) (lf 855786745484361882)) (lf 1974477) (lf 125356808921188)) (node (node (lf 53328528744465) (lf 123158187999296) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 8191102048734865047574) (lf 1630279) (lf 1630279)) (lf 140204243271870) (lf 85767678558232))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 17047486560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101206735) (lf 972881985465417790) (lf 15101206735) (lf 15101206735)) (lf 3490125)) (node (node (lf 927837190414745734) (lf 8486529189186280128556) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1482805) (lf 5903633718300100444168) (lf 1482805) (lf 1482805)) (lf 12986944728738332016672) (lf 810733703893778460)) (node (node (lf 48929945329673) (lf 126456051843126) (lf 48929945329673) (lf 48929945329673)) (node (lf 140200551833775) (lf 936849886958714892) (lf 140200551833775) (lf 140200551833775)) (lf 1144046262788341966) (lf 13690830859)) (node (node (lf 2886000675) (lf 13690912844) (lf 2886000675) (lf 2886000675)) (node (lf 14027366537) (lf 7674737329858134196246) (lf 14027366537) (lf 14027366537)) (lf 3227913) (lf 98961818288152))) (node (node (node (lf 188423) (lf 10469687324) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 17047617648) (lf 3288719403) (lf 3288719403)) (node (lf 14564352197) (lf 8191327250706466537534) (lf 14564352197) (lf 14564352197)) (lf 3391845)) (node (node (lf 14026940553) (lf 1080966177230815284) (lf 14026940553) (lf 14026940553)) (node (lf 170428463505430) (lf 7305631303900850290696) (lf 170428463505430) (lf 170428463505430)) (lf 1035953273856082082) (lf 819754097288069172)) (node (node (lf 981886983751221386) (lf 125356808634454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115624272032) (lf 6493974571253223391252) (lf 106115624272032) (lf 106115624272032)) (lf 132507191877809) (lf 1785867)) (node (node (lf 15369281699) (lf 125358956118102) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 1071941381092343834) (lf 981896882577490058) (lf 981896882577490058)) (lf 3490073) (lf 139650862153752))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 10067181590) (lf 16040583343) (lf 16040583343)) (lf 53332287348761) (lf 3424633)) (node (node (lf 14161240211) (lf 139652607934516) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 7674728314962298044424) (lf 136901614297269) (lf 136901614297269)) (lf 131407143526599) (lf 864791193073483830)) (node (node (lf 87971467575436) (lf 1080990366889279590) (lf 87971467575436) (lf 87971467575436)) (node (lf 8338874188302428700867) (lf 6125039690877872898070) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1144050661371723958) (lf 139653278367755)) (node (node (lf 88859811120685952352403462) (lf 16107044950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027432133) (lf 7305793446681575456800) (lf 14027432133) (lf 14027432133)) (lf 3506477) (lf 17047437336))))) (node (node (node (node (node (lf 155653) (lf 139653009899544) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 1026943874973335648) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 8191327234213792120864) (lf 1695823) (lf 1695823)) (lf 3326257)) (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 12349341728) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2040025) (lf 3187075)) (node (node (lf 29138736029701) (lf 125356405981236) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184565) (lf 8191327221019652587528) (lf 136902151184565) (lf 136902151184565)) (lf 1108016365720846534) (lf 1035927978913873974)) (node (node (lf 6375612447) (lf 1117024661466447984) (lf 6375612447) (lf 6375612447)) (node (lf 13758931139) (lf 8191075027137100775446) (lf 13758931139) (lf 13758931139)) (lf 206716307046488) (lf 1117019160485757030))) (node (node (node (lf 1597575) (lf 981879287236100124) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 139654621511800) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714439) (lf 8191327237512327004198) (lf 16040714439) (lf 16040714439)) (lf 3522881)) (node (node (lf 647215) (lf 9150503889449974857772) (lf 647215) (lf 647215)) (node (lf 8855301943827497320592) (lf 5903588682303826657288) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140202833862863) (lf 9060401176)) (node (node (lf 100065692762246) (lf 112162400469046) (lf 100065692762246) (lf 100065692762246)) (node (lf 1432179870104141854) (lf 7969687071156861091852) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 131956697825452) (lf 131953878687856)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 882806692101259286) (lf 13893165251) (lf 13893165251)) (lf 3187075) (lf 1116978477548142616))) (node (node (node (lf 10000343173) (lf 1116994972639232028) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 999907981276201030) (lf 123709085556881) (lf 123709085556881)) (lf 3342673)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740197) (lf 828744803935240200) (lf 101716973740197) (lf 101716973740197)) (lf 123709622460577) (lf 10469212171)) (node (node (lf 10330573015638421438472) (lf 9150666024534118629430) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1581121) (lf 909804097522712588) (lf 1581121) (lf 1581121)) (lf 1144045712428351662) (lf 704519)) (node (node (lf 11476983971) (lf 9150593979034708475980) (lf 11476983971) (lf 11476983971)) (node (lf 114362498449544) (lf 7674755344256643710998) (lf 114362498449544) (lf 114362498449544)) (lf 3162383) (lf 12214255640))) (node (node (node (lf 1368199) (lf 1117012564825276444) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 81373255860236) (lf 4228243495) (lf 4228243495)) (node (lf 14497235092) (lf 972886378143219782) (lf 14497235092) (lf 14497235092)) (lf 3457383)) (node (node (lf 1543675923) (lf 8855301945472603127860) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 828752500516749320) (lf 105015642742935) (lf 105015642742935)) (lf 195719848296484) (lf 1035926877187244039)) (node (node (lf 18143888187405) (lf 131956026589296) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 720657311219318804) (lf 4765294659) (lf 4765294659)) (lf 2023603) (lf 15033171979)) (node (node (lf 15369347237) (lf 1080987063388209238) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 8191102054232423186464) (lf 42336231399437) (lf 42336231399437)) (lf 3440925) (lf 1117004865827602456)))) (node (node (node (node (lf 548875) (lf 1117018059967332376) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 15302606948) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 792723701350400036) (lf 5302214727) (lf 5302214727)) (lf 3473717)) (node (node (lf 81000834017446539126980612) (lf 98967589650476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 130852622024736) (lf 106114751783085) (lf 106114751783085)) (lf 122610245001371) (lf 85770966892555)) (node (node (lf 99516339626117) (lf 126455917625396) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911276699) (lf 7453151215494289850380) (lf 105015911276699) (lf 105015911276699)) (lf 1108016365720617126) (lf 12214951990)) (node (node (lf 1318945) (lf 9150503900445091135552) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 7231862349700968775702) (lf 15369543875) (lf 15369543875)) (lf 136905708208312) (lf 16644104312))) (node (node (node (lf 1335443) (lf 837768497206820892) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 9150612004428334268512) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 1071957877793341482) (lf 62128917192783) (lf 62128917192783)) (lf 3162439)) (node (node (lf 1433745) (lf 1008926174841929772) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 5534689829625983565832) (lf 12148170899) (lf 12148170899)) (lf 139653010940110) (lf 1105944)) (node (node (lf 13745439023113) (lf 14631223350) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200686117051) (lf 7305631306099873546252) (lf 140200686117051) (lf 140200686117051)) (lf 140203907735783) (lf 17047175307)) (node (node (lf 123156108116112) (lf 126456722931776) (lf 123156108116112) (lf 123156108116112)) (node (lf 14027382981) (lf 999900282413105174) (lf 14027382981) (lf 14027382981)) (lf 3326211) (lf 119858310512664))) (node (node (node (lf 13221601413) (lf 8855301932278463594524) (lf 13221601413) (lf 13221601413)) (node (lf 11611234469) (lf 1144046262049177700) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353681) (lf 1071971072872398928) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 5436088337) (lf 100067638165556) (lf 5436088337) (lf 5436088337)) (node (lf 101167217918116) (lf 8191029983444245594120) (lf 101167217918116) (lf 101167217918116)) (lf 1013431976446263456) (lf 819749699241558060)) (node (node (lf 102814874558611) (lf 12886425664) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 828744804740546580) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 62129454063665) (lf 131950455947350)) (node (node (lf 15235113123) (lf 9150611993433217990732) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 8191327228716233981974) (lf 1663051) (lf 1663051)) (lf 3293455) (lf 131953878499352))) (node (node (node (lf 1188959098322862084) (lf 9150593952646429409308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 111060070252556) (lf 12819243183) (lf 12819243183)) (lf 52232775721031) (lf 3441009)) (node (node (lf 10403094675) (lf 1008905279020646452) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 855785093397463048) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892455) (lf 12080021515)) (node (node (lf 1279039888305586188) (lf 1080987068354396256) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 7453367392674450538516) (lf 14161584323) (lf 14161584323)) (lf 135255098540210) (lf 15301927012)) (node (node (lf 99517413499013) (lf 15301640278) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495237412451287052) (lf 7969786161343779700768) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162407) (lf 131948912230424)))) (node (node (node (node (lf 1106053) (lf 139653412601880) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 15436824678) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 1071946878650482724) (lf 14027448523) (lf 14027448523)) (lf 3522871)) (node (node (lf 112710479093893) (lf 1144014372453400620) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 12349472816) (lf 12953460909) (lf 12953460909)) (lf 120410617757850) (lf 136348502523915)) (node (node (lf 810733704834072708) (lf 131953475846196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 104466155454618) (lf 6051207673089068548108) (lf 104466155454618) (lf 104466155454618)) (lf 66528037642341) (lf 105565599621184)) (node (node (lf 53328528777241) (lf 14631305280) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543813) (lf 828753600967917590) (lf 15369543813) (lf 15369543813)) (lf 140204310257855) (lf 139654083960944))) (node (node (node (lf 872488965) (lf 98966515908636) (lf 872488965) (lf 872488965)) (node (lf 783720904639398026) (lf 1144040764222521440) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12396716473473078771728) (lf 1071957878195994672) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3342663)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 828743704423596040) (lf 12550824099) (lf 12550824099)) (lf 1585320401457315920) (lf 136348502523928)) (node (node (lf 48929945346057) (lf 8855464076158700388406) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 765688909446594572) (lf 105015911309487) (lf 105015911309487)) (lf 140203907735727) (lf 12885426187)) (node (node (lf 1335331) (lf 136352327729216) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 7453367393773962166294) (lf 14027382921) (lf 14027382921)) (lf 3547567) (lf 139649519812632))) (node (node (node (lf 7231862348606289805445) (lf 112160655638556) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 1144046262183395430) (lf 11611185293) (lf 11611185293)) (node (lf 1728659) (lf 1071978769453793374) (lf 1728659) (lf 1728659)) (lf 3490145)) (node (node (lf 11879456909) (lf 119859251150900) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 6125039683181291503624) (lf 1499191) (lf 1499191)) (lf 15369789603) (lf 11543863340)) (node (node (lf 837755303000948874) (lf 13691732044) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691323553) (lf 7969687075554907602964) (lf 106115691323553) (lf 106115691323553)) (lf 1657386792259289136) (lf 125358956437604)) (node (node (lf 55528894275589) (lf 136353133035596) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 6051252716781923729434) (lf 120410416439491) (lf 120410416439491)) (lf 3293463) (lf 12885426200))) (node (node (node (lf 1187977) (lf 8855464061865049227292) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 12349259798) (lf 16040452267) (lf 16040452267)) (lf 1540279456911376406) (lf 3252619)) (node (node (lf 12013723795) (lf 1026940573888315444) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 999900281473581064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 1116991672695062580)) (node (node (lf 88521223348365) (lf 1117018064396681316) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 7674755343157132083220) (lf 15235342531) (lf 15235342531)) (lf 17114783975) (lf 1117018061242564708)) (node (node (lf 10846928735012479320070) (lf 15435874390) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980293) (lf 972878685319921696) (lf 13758980293) (lf 13758980293)) (lf 3326247) (lf 1785880)))) (node (node (node (node (lf 1597573) (lf 1117024657037197336) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 16644784248) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 101166210678822) (lf 13893198023) (lf 13893198023)) (lf 3309887)) (node (node (lf 7527046280383705464964) (lf 1116994973712973868) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460881) (lf 14899675230) (lf 12953460881) (lf 12953460881)) (lf 53332690001951) (lf 98965106622488)) (node (node (lf 47830836387863) (lf 1144046258827952180) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 7453160222693544607756) (lf 1564735) (lf 1564735)) (lf 1974445) (lf 126456320548966)) (node (node (lf 53330676293657) (lf 8855446067257749012544) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687883331) (lf 747680008495218710) (lf 56630687883331) (lf 56630687883331)) (lf 140204243140798) (lf 1008892084880637976))) (node (node (node (lf 1409392645) (lf 119859250954268) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 9150666047623862812768) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 104465953521726) (lf 16174948559) (lf 16174948559)) (lf 3539277)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (node (lf 20669964324) (lf 6051207670890045292552) (lf 20669964324) (lf 20669964324)) (lf 1585320401054597152) (lf 819740903148535836)) (node (node (lf 48930482233353) (lf 1144040761403949110) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327662) (lf 972878683977744396) (lf 864796144299327662) (lf 864796144299327662)) (lf 1144046262788341934) (lf 1117004866834595916)) (node (node (lf 11208532131) (lf 1117004865827684428) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 7969885235038023893014) (lf 14564237449) (lf 14564237449)) (lf 3293449) (lf 1008905279020367896))) (node (node (node (lf 319495) (lf 1116978477548617756) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 17047683192) (lf 3288719399) (lf 3288719399)) (node (lf 14564352149) (lf 909834883848290372) (lf 14564352149) (lf 14564352149)) (lf 3424613)) (node (node (lf 11879587985) (lf 139650460450868) (lf 11879587985) (lf 11879587985)) (node (lf 170427993604118) (lf 7674566185375712411656) (lf 170427993604118) (lf 170427993604118)) (lf 1876069) (lf 102266662084660)) (node (node (lf 1286173) (lf 1523798) (lf 1286173) (lf 1286173)) (node (lf 106115624206496) (lf 828750302298767380) (lf 106115624206496) (lf 106115624206496)) (lf 16174948529) (lf 1785995)) (node (node (lf 99517413499043) (lf 1785942) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982089117834) (lf 828752502127362080) (lf 981897982089117834) (lf 981897982089117834)) (lf 3522841) (lf 112155958018072))) (node (node (node (lf 614411) (lf 8855473069064303984668) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 130851950936086) (lf 1450033) (lf 1450033)) (lf 66526426882073) (lf 3449251)) (node (node (lf 7748434236364146507923) (lf 8412724202890844700724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8191246156226359771144) (lf 12953526455) (lf 12953526455)) (lf 131407143526567) (lf 918834388602028086)) (node (node (lf 86321998758028) (lf 139653413290086) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 6493974572352735019030) (lf 1613893) (lf 1613893)) (lf 2039929) (lf 15436144742)) (node (node (lf 12282290339) (lf 16643981398) (lf 12282290339) (lf 12282290339)) (node (lf 114912724033677) (lf 7969885240535582031904) (lf 114912724033677) (lf 114912724033677)) (lf 3522861) (lf 1026943867054456856))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703896) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 15034171488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 972865487422292000) (lf 5436465223) (lf 5436465223)) (lf 3375413)) (node (node (lf 1155085) (lf 17046929436) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 108862389141536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 16711950553) (lf 3219847)) (node (node (lf 99516339626131) (lf 8855464075059188760628) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 972852293282758664) (lf 16711622837) (lf 16711622837)) (lf 1108016365720846502) (lf 12214255623)) (node (node (lf 2080595991) (lf 139654084378736) (lf 2080595991) (lf 2080595991)) (node (lf 1614019) (lf 720658410730946582) (lf 1614019) (lf 1614019)) (lf 136905775325369) (lf 139653412872294))) (node (node (node (lf 1204363) (lf 8264916049926136627228) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 8486529217773582450784) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845519) (lf 972868785957175334) (lf 16040845519) (lf 16040845519)) (lf 3547567)) (node (node (lf 81605370723245044590002182) (lf 1008900880974135340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 7231754255613330292744) (lf 12282405043) (lf 12282405043)) (lf 140202699612367) (lf 14630838296)) (node (node (lf 10134634630) (lf 9150503894947532996662) (lf 10134634630) (lf 10134634630)) (node (lf 1432179319744348190) (lf 6051252709085342334988) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1957999) (lf 131953878720624)) (node (node (lf 123708011454621) (lf 8855464081656258527296) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503777987) (lf 891813891356016662) (lf 15503777987) (lf 15503777987)) (lf 3195139) (lf 139648445939736))) (node (node (node (lf 11074084997) (lf 8412580074508629049372) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510458380) (lf 136354743648356) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16175079633) (lf 108864000032838) (lf 16175079633) (lf 16175079633)) (lf 3359063)) (node (node (lf 3288473609) (lf 17047060524) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740181) (lf 7305586267904576503816) (lf 101716973740181) (lf 101716973740181)) (lf 123709958062288) (lf 1080949681536499740)) (node (node (lf 1269787) (lf 1144046258962169910) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 5903633724897170210836) (lf 35738356162593) (lf 35738356162593)) (lf 1974385) (lf 1106006)) (node (node (lf 12013854883) (lf 8486529206778466173004) (lf 12013854883) (lf 12013854883)) (node (lf 118760544960648) (lf 909809595080851478) (lf 118760544960648) (lf 118760544960648)) (lf 3211535) (lf 14631256088))) (node (node (node (lf 1630343) (lf 139652607737884) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 84671790792716) (lf 7449468967) (lf 7449468967)) (node (lf 118761350267028) (lf 1071965570348154950) (lf 118761350267028) (lf 118761350267028)) (lf 3309929)) (node (node (lf 1812111379) (lf 981896881033019444) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 828753600028393480) (lf 135802505322663) (lf 135802505322663)) (lf 1603338648727093284) (lf 1035926879402246196)) (node (node (lf 1279039888305635348) (lf 136354073100408) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 738671709728833556) (lf 5033746499) (lf 5033746499)) (lf 1859795) (lf 15033524320)) (node (node (lf 12148056197) (lf 1117015860944044118) (lf 12148056197) (lf 12148056197)) (node (lf 44535388872717) (lf 747685506053357600) (lf 44535388872717) (lf 44535388872717)) (lf 3473693) (lf 125351037157400)))) (node (node (node (node (lf 286739) (lf 139653278367768) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 1080989269525135460) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 972878685588357156) (lf 6375989319) (lf 6375989319)) (lf 3506485)) (node (node (lf 95118293082253) (lf 1144013272941756460) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460911) (lf 12349374500) (lf 12953460911) (lf 12953460911)) (lf 122060489244874) (lf 98965106622475)) (node (node (lf 10537312389) (lf 8855473082258443518004) (lf 10537312389) (lf 10537312389)) (node (lf 105015911211163) (lf 7674512144379207122956) (lf 105015911211163) (lf 105015911211163)) (lf 62129454243941) (lf 1116992772206690358)) (node (node (lf 35736342749209) (lf 12885606464) (lf 35736342749209) (lf 35736342749209)) (node (lf 1679557) (lf 7305649325995941199894) (lf 1679557) (lf 1679557)) (lf 16711876792) (lf 16644137080))) (node (node (node (lf 1597587) (lf 7527082315773431414812) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 1144039664710877280) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 936849889374634032) (lf 62128917192781) (lf 62128917192781)) (lf 3211591)) (node (node (lf 1695889) (lf 14631141420) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 5682263782215928414216) (lf 12550856883) (lf 12550856883)) (lf 139652943790286) (lf 196619)) (node (node (lf 48929945346069) (lf 123157516910646) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372719) (lf 7969714092754625363980) (lf 106115691372719) (lf 106115691372719)) (lf 132507192058063) (lf 105562176667712)) (node (node (lf 123158188531868) (lf 8855473088855513284672) (lf 123158188531868) (lf 123158188531868)) (node (lf 14564253893) (lf 101165136936982) (lf 14564253893) (lf 14564253893)) (lf 3449251) (lf 1008900880973791256))) (node (node (node (lf 11074183301) (lf 9150449837458353291292) (lf 11074183301) (lf 11074183301)) (node (lf 11611234445) (lf 1144050660095754340) (lf 11611234445) (lf 11611234445)) (node (lf 8855446076609906966672) (lf 999917876880851032) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3408225)) (node (node (lf 5436219409) (lf 9150404814656219037748) (lf 5436219409) (lf 5436219409)) (node (lf 101167217918100) (lf 675614717875765256) (lf 101167217918100) (lf 101167217918100)) (lf 123709555343520) (lf 102266125246508)) (node (node (lf 120407060603027) (lf 1080969476168351808) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 7969669061156398088212) (lf 175926222913568) (lf 175926222913568)) (lf 1657386792662138960) (lf 136348502523990)) (node (node (lf 8338730055520019054755) (lf 1144039663368699980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 972859989864153110) (lf 113813212455107) (lf 113813212455107)) (lf 3162391) (lf 136351925075992))) (node (node (node (lf 1188963496369373188) (lf 1144037461124186140) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 16040468655) (lf 9396092940) (lf 16040468655) (lf 16040468655)) (lf 48934106488855) (lf 3457393)) (node (node (lf 12013707411) (lf 12080300084) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 882806691161735176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 61029942616135) (lf 12080734260)) (node (node (lf 88521223397525) (lf 1035953271103864932) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 7674728321559367811092) (lf 15235326147) (lf 15235326147)) (lf 17114800375) (lf 15301640203)) (node (node (lf 125906229436549) (lf 1080989262411497558) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495239061920055308) (lf 855785095008075808) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3211559) (lf 136347495612440)))) (node (node (node (node (lf 1138821) (lf 16107044888) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 1080990369036763238) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 936849888703545382) (lf 14027448519) (lf 14027448519)) (lf 3162431)) (node (node (lf 112711552966797) (lf 119859251085356) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 13154844740) (lf 11879686289) (lf 11879686289)) (lf 999919527894007962) (lf 17046757387)) (node (node (lf 1237015) (lf 136351522422836) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 828744804203675660) (lf 104466155389082) (lf 104466155389082)) (lf 1621361844068098150) (lf 12483354710)) (node (node (lf 53330676293661) (lf 1080983770222166080) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 7305658333195195957270) (lf 13758931077) (lf 13758931077)) (lf 140203773386943) (lf 139654620831864))) (node (node (node (lf 1409359877) (lf 8855247889082935050268) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 131956428636256) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448525) (lf 1071953475720249392) (lf 14027448525) (lf 14027448525)) (lf 3391821)) (node (node (lf 1695879) (lf 9150593961442522431532) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 7969660047360073564168) (lf 12550824083) (lf 12550824083)) (lf 1585320401457315872) (lf 17046757400)) (node (node (lf 18143619751945) (lf 9150611981338590085174) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551866551) (lf 828759097855049740) (lf 140200551866551) (lf 140200551866551)) (lf 140203773452495) (lf 1116998269764829248)) (node (node (lf 2617548835) (lf 17047224384) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 7674728322658879438870) (lf 14564253833) (lf 14564253833)) (lf 3178761) (lf 102266661404696))) (node (node (node (lf 1105927) (lf 9150503880653881835548) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1144050660229972070) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 130854232637544) (lf 14698569923) (lf 14698569923)) (lf 3514795)) (node (node (lf 14026940557) (lf 1026922981702271028) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 6493974564656153624584) (lf 34638307581975) (lf 34638307581975)) (lf 15504007363) (lf 1116987274648551468)) (node (node (lf 981870491076804746) (lf 1117004870257147980) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115288670369) (lf 6051252713483388846100) (lf 106115288670369) (lf 106115288670369)) (lf 16175194321) (lf 126458468032614)) (node (node (lf 11611185315) (lf 17047322700) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 7305631313796454940698) (lf 927853687049044106) (lf 927853687049044106)) (lf 3408153) (lf 1080969471201902616))) (node (node (node (lf 106507) (lf 9150611967044938924060) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 104463671476246) (lf 12819226791) (lf 12819226791)) (lf 1777753) (lf 3375481)) (node (node (lf 14161207443) (lf 14631206964) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 101164197412872) (lf 106115288719541) (lf 106115288719541)) (lf 1612349146718330950) (lf 139650057429044)) (node (node (lf 720662262378037388) (lf 139653279072356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161633475) (lf 1071938082557460500) (lf 14161633475) (lf 14161633475)) (lf 17114783927) (lf 139653278367751)) (node (node (lf 10847144907794593103878) (lf 1080990361923141718) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 999900283084193824) (lf 112713566560397) (lf 112713566560397)) (lf 3162411) (lf 131956025983000)))) (node (node (node (node (lf 1138823) (lf 139654083772440) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 2080986) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 1071957877524906022) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 7527046286980976582794) (lf 8265006130714777223212) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174817457) (lf 1507432) (lf 16174817457) (lf 16174817457)) (lf 1576312102153994270) (lf 100064618266648)) (node (node (lf 47832447000599) (lf 12483739702) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211759) (lf 7674521151578461880332) (lf 35738356211759) (lf 35738356211759)) (lf 1876173) (lf 1523847)) (node (node (lf 53330676293649) (lf 9150593972437638709312) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687948871) (lf 8781397859094644441110) (lf 56630687948871) (lf 56630687948871)) (lf 140203706269886) (lf 1026906483658555416))) (node (node (node (lf 4630618117) (lf 1026922980091658268) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1144046261780742240) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 107764488405060) (lf 15101206733) (lf 15101206733)) (lf 3178833)) (node (node (lf 1140957193) (lf 9150611975841031946284) (lf 1140957193) (lf 1140957193)) (node (lf 20669964308) (lf 6124994647185017716744) (lf 20669964308) (lf 20669964308)) (lf 123710025179345) (lf 85770967367708)) (node (node (lf 10330573015638421454868) (lf 131953610063926) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1144019871287689390) (lf 101164465848332) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1080995317645164718) (lf 14630838358)) (node (node (lf 11476967587) (lf 1026940575498928204) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 8191246163922941165590) (lf 14564335753) (lf 14564335753)) (lf 3326217) (lf 1035926877187244056))) (node (node (node (lf 581639) (lf 1026940572277702684) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 1144050660901060720) (lf 4228259887) (lf 4228259887)) (node (lf 14161584277) (lf 936856481612562500) (lf 14161584277) (lf 14161584277)) (lf 3457381)) (node (node (lf 14027071633) (lf 8412580087702768582708) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 7969714090555602108424) (lf 105015777091751) (lf 105015777091751)) (lf 57731139018789) (lf 864790093561856052)) (node (node (lf 18143888236565) (lf 131953878499414) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 7305631310497920057364) (lf 869299194036617376) (lf 869299194036617376)) (lf 132507124760752) (lf 131956026204272)) (node (node (lf 125906229436579) (lf 131956025983062) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 828753601639006240) (lf 1679437) (lf 1679437)) (lf 3162395) (lf 119860458258456))) (node (node (node (lf 1155211) (lf 9150620974244193681436) (lf 1155211) (lf 1155211)) (node (lf 62126769446959) (lf 93468823470106) (lf 62126769446959) (lf 62126769446959)) (lf 66526963769369) (lf 3473785)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 891787499989942280) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941383) (lf 100064618528822)) (node (node (lf 87971467526284) (lf 16107651184) (lf 87971467526284) (lf 87971467526284)) (node (lf 1459208065340948484) (lf 828750302432985110) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 206716307046488) (lf 15435874315)) (node (node (lf 15503515811) (lf 2080854) (lf 15503515811) (lf 15503515811)) (node (lf 14027432077) (lf 8191246169420499304480) (lf 14027432077) (lf 14027432077)) (lf 3178801) (lf 15033171992))))) (node (node (node (node (node (lf 548869) (lf 15301640216) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 139653010899040) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 1071944679627227168) (lf 6376005711) (lf 6376005711)) (lf 3391797)) (node (node (lf 42334217805837) (lf 9150666010240467468316) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 118757993938976) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 122610245066955) (lf 3416479)) (node (node (lf 10537312403) (lf 9150611980239078457396) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 6051198665889813790732) (lf 16711688377) (lf 16711688377)) (lf 1071983720075411622) (lf 12214919222)) (node (node (lf 6375596059) (lf 139654621249656) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 6125057705276382412822) (lf 15369543875) (lf 15369543875)) (lf 16712122584) (lf 16107233392))) (node (node (node (lf 1335435) (lf 94568469331996) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 792726999885283370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3195205)) (node (node (lf 1187979) (lf 11543429164) (lf 1187979) (lf 1187979)) (node (lf 12550840499) (lf 7453115184498247565320) (lf 12550840499) (lf 12550840499)) (lf 123160269373646) (lf 125353386082328)) (node (node (lf 12215050374) (lf 12214517814) (lf 12215050374) (lf 12215050374)) (node (lf 106115691405495) (lf 828750301761896460) (lf 106115691405495) (lf 106115691405495)) (lf 62129856897071) (lf 136351925198968)) (node (node (lf 123708011454609) (lf 9150611986836148224064) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 936849887629803542) (lf 15503843527) (lf 15503843527)) (lf 3252619) (lf 864785690750451736))) (node (node (node (lf 10000375941) (lf 8486367050803601473564) (lf 10000375941) (lf 10000375941)) (node (lf 1351104630041640972) (lf 17047519332) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15101206673) (lf 1071965575314260038) (lf 15101206673) (lf 15101206673)) (lf 3424599)) (node (node (lf 5435957257) (lf 9150666019036560490540) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 7674521149379438624776) (lf 99517816152213) (lf 99517816152213)) (lf 123709958062240) (lf 1116978478555529244)) (node (node (lf 10404098780955983101962) (lf 1026926280639807552) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 175926223028272) (lf 6051207677487115059220) (lf 175926223028272) (lf 175926223028272)) (lf 62129856913457) (lf 704523)) (node (node (lf 15235080355) (lf 125358016593996) (lf 15235080355) (lf 15235080355)) (node (lf 118761216065672) (lf 8191291199919214952470) (lf 118761216065672) (lf 118761216065672)) (lf 3244303) (lf 125356808634392))) (node (node (node (lf 1122313) (lf 8412724189696705167388) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 87970325725196) (lf 11879702699) (lf 11879702699)) (node (lf 14094467220) (lf 1071971067906293840) (lf 14094467220) (lf 14094467220)) (lf 3285391)) (node (node (lf 1812127763) (lf 112162266251316) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 7969741112153366380552) (lf 135801968320663) (lf 135801968320663)) (lf 15369543845) (lf 12080021511)) (node (node (lf 1279039888305635340) (lf 17047437498) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 747678908983590932) (lf 13356277955) (lf 13356277955)) (lf 1859763) (lf 1035953267681312868)) (node (node (lf 15369412773) (lf 139653009899606) (lf 15369412773) (lf 15369412773)) (node (lf 1495239061920104516) (lf 7305676353091263610912) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3522845) (lf 126450683002904)))) (node (node (node (node (lf 548899) (lf 15435874328) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 1117018066544164964) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 101166076461092) (lf 7449731143) (lf 7449731143)) (lf 3522869)) (node (node (lf 112710479126669) (lf 100067101294636) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 12349390886) (lf 16174686383) (lf 16174686383)) (lf 122060489244826) (lf 100064618266635)) (node (node (lf 12147990677) (lf 9150620987438333214772) (lf 12147990677) (lf 12147990677)) (node (lf 102816351084699) (lf 7969660049559096819724) (lf 102816351084699) (lf 102816351084699)) (lf 66527500755045) (lf 139650190983175)) (node (node (lf 53328528793625) (lf 1116998268757917760) (lf 53328528793625) (lf 53328528793625)) (node (lf 1876165) (lf 7453223278585886048278) (lf 1876165) (lf 1876165)) (lf 140204310388959) (lf 2080779))) (node (node (node (lf 1597603) (lf 981883685282676764) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 126458870415456) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396644407632502292496) (lf 972878686393663536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3227975)) (node (node (lf 1433739) (lf 1080983768879988780) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 5903624711100845686792) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 1138712)) (node (node (lf 18143619768329) (lf 8486529194683838267446) (lf 18143619768329) (lf 18143619768329)) (node (lf 140200686117047) (lf 720652913172807692) (lf 140200686117047) (lf 140200686117047)) (lf 132507192058031) (lf 119859653435456)) (node (node (lf 1008911880453062800) (lf 1144040762075037760) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277897) (lf 1071957876451164182) (lf 13356277897) (lf 13356277897)) (lf 3482023) (lf 11543085080))) (node (node (node (lf 13221666949) (lf 1144019868937879580) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 118759604682840) (lf 1794259) (lf 1794259)) (lf 3440993)) (node (node (lf 9731940489) (lf 1144014372990271540) (lf 9731940489) (lf 9731940489)) (node (lf 99517749035156) (lf 8781325793804024987656) (lf 99517749035156) (lf 99517749035156)) (lf 15504023779) (lf 1026915282100977708)) (node (node (lf 120409073885339) (lf 1116998273187381312) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691389105) (lf 8191029990041315360788) (lf 106115691389105) (lf 106115691389105)) (lf 1657386792662138928) (lf 17046757462)) (node (node (lf 1351717) (lf 8855473095452583051340) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 999881587628425238) (lf 120410416455883) (lf 120410416455883)) (lf 3227927) (lf 1026926274868150296))) (node (node (node (lf 1188963496839159814) (lf 8486529180390187106332) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745452199) (lf 87970996813846) (lf 11745452199) (lf 11745452199)) (lf 52232641372183) (lf 3482023)) (node (node (lf 14161191059) (lf 1080962874132316212) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 891813890416492552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029942616103) (lf 1080962874132037639)) (node (node (lf 88521223397517) (lf 15302344804) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 882786897804951572) (lf 13624729795) (lf 13624729795)) (lf 16712130791) (lf 1080989263955099748)) (node (node (lf 8412526040113556504708) (lf 1117018059967332438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 882806692772347936) (lf 114912724082885) (lf 114912724082885)) (lf 3227943) (lf 17046355992)))) (node (node (node (node (lf 1204357) (lf 16643981336) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 139653413552230) (lf 12416491657) (lf 12416491657)) (node (lf 14966989007) (lf 972878685722574886) (lf 14966989007) (lf 14966989007)) (lf 3244351)) (node (node (lf 6346382602072256233604) (lf 1008908582655885356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686381) (lf 13289062470) (lf 16174686381) (lf 16174686381)) (lf 1826911) (lf 85770966892568)) (node (node (lf 47830433718291) (lf 17047126068) (lf 47830433718291) (lf 47830433718291)) (node (lf 102816283967642) (lf 7231799293808627335180) (lf 102816283967642) (lf 102816283967642)) (lf 1974501) (lf 14631256203)) (node (node (lf 35736342700049) (lf 8412724209487914467392) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 7969741119849947774998) (lf 15369543813) (lf 15369543813)) (lf 140204243271902) (lf 774704900767711256))) (node (node (node (lf 2483101701) (lf 1144013271868014620) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 136354475212896) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085573325) (lf 936853188446388286) (lf 123709085573325) (lf 123709085573325)) (lf 3457357)) (node (node (lf 1695919) (lf 1144037462197927980) (lf 1695919) (lf 1695919)) (node (lf 6863008549520194945170) (lf 8191020976244990836744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1585320401457250336) (lf 17046790168)) (node (node (lf 48930482233365) (lf 1144039661892304950) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866543) (lf 792710507210866700) (lf 140200551866543) (lf 140200551866543)) (lf 140203773452463) (lf 139650862735424)) (node (node (lf 2885984291) (lf 1144046259633258560) (lf 2885984291) (lf 2885984291)) (node (lf 14564335813) (lf 882787997316579350) (lf 14564335813) (lf 14564335813)) (lf 3211529) (lf 918833285130780696))) (node (node (node (lf 73735) (lf 1008892084881113116) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 8191246185913173721150) (lf 14698569875) (lf 14698569875)) (lf 3539297)) (node (node (lf 10805715081) (lf 12483723316) (lf 10805715081) (lf 10805715081)) (node (lf 1396149973036613654) (lf 828750301493461000) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 15504007331) (lf 139649520590892)) (node (node (lf 981886983818403978) (lf 139651668459596) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115624272048) (lf 6125039689778361270292) (lf 106115624272048) (lf 106115624272048)) (lf 16175194289) (lf 1785991)) (node (node (lf 12148056227) (lf 9150666036628746534988) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300426) (lf 7969714100451206758426) (lf 981897982156300426) (lf 981897982156300426)) (lf 3424537) (lf 1116998268757737496))) (node (node (node (lf 221195) (lf 1144039660147474460) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 118757322850326) (lf 16040452263) (lf 16040452263)) (lf 66526963769431) (lf 3408249)) (node (node (lf 12013756563) (lf 1080983769416859700) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 7453367386077380771848) (lf 12416639157) (lf 12416639157)) (lf 1612349146718330918) (lf 102266796302390)) (node (node (lf 87971467575444) (lf 15436562534) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235375299) (lf 7305604289999667413014) (lf 15235375299) (lf 15235375299)) (lf 16577781943) (lf 139653278654564)) (node (node (lf 10847144912193109417990) (lf 139653412601942) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980237) (lf 101165808025632) (lf 13758980237) (lf 13758980237)) (lf 3440941) (lf 136354072559640)))) (node (node (node (node (lf 1204359) (lf 139654620708888) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 1117024663613931632) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 8191246172719034187814) (lf 16040714443) (lf 16040714443)) (lf 3408193)) (node (node (lf 7527046286980775231620) (lf 105564659515436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 5460866824533992112136) (lf 16174686353) (lf 16174686353)) (lf 123710025195727) (lf 12483354648)) (node (node (lf 84022336846697872777953286) (lf 105565330604086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211743) (lf 675616916899020812) (lf 35738356211743) (lf 35738356211743)) (lf 1876141) (lf 1523723)) (node (node (lf 87045020344130017658339344) (lf 1144037463540105280) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027664488512300269574) (lf 7969786155846221561878) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1148553160883421374) (lf 10469212184))) (node (node (node (lf 2483200005) (lf 12483526684) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174948557) (lf 936857586492899398) (lf 16174948557) (lf 16174948557)) (lf 3244369)) (node (node (lf 3288473613) (lf 8855473077860397006892) (lf 3288473613) (lf 3288473613)) (node (lf 169328347742228) (lf 6272568599774962565128) (lf 169328347742228) (lf 169328347742228)) (lf 123710025179297) (lf 1026906486007955484)) (node (node (lf 10330573011789929414664) (lf 136351656640566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019871287656622) (lf 1071957875780075532) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1144046262788145326) (lf 125353386082390)) (node (node (lf 12013838499) (lf 14631403596) (lf 12013838499) (lf 12013838499)) (node (lf 118761216065732) (lf 891795196571336726) (lf 118761216065732) (lf 118761216065732)) (lf 3195149) (lf 12080021528))) (node (node (node (lf 1122439) (lf 14631010332) (lf 1122439) (lf 1122439)) (node (lf 7449485359) (lf 82472499068936) (lf 7449485359) (lf 7449485359)) (node (lf 14564237461) (lf 909835983359918150) (lf 14564237461) (lf 14564237461)) (lf 3506533)) (node (node (lf 14027202705) (lf 8486367063997741006900) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 8191075019440519381000) (lf 105015777091735) (lf 105015777091735)) (lf 195720049893444) (lf 98965106901044)) (node (node (lf 18143888236557) (lf 125358956822628) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 7969714097152671875092) (lf 106115221553312) (lf 106115221553312)) (lf 2023651) (lf 17047437447)) (node (node (lf 12148121765) (lf 1026943867054456918) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 7305658338692754096160) (lf 44535388921925) (lf 44535388921925)) (lf 3195163) (lf 1026932871938015256))) (node (node (node (lf 1269899) (lf 1144040759659118620) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 114359544709146) (lf 62126769446957) (lf 62126769446957)) (lf 1843417) (lf 3506553)) (node (node (lf 29138736029715) (lf 8855446060660679245876) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711622839) (lf 7674755336560062316552) (lf 16711622839) (lf 16711622839)) (lf 135805726941351) (lf 119858982346806)) (node (node (lf 2214846487) (lf 16644522104) (lf 2214846487) (lf 2214846487)) (node (lf 1459221259480481796) (lf 7305631311597431685142) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 25233924200) (lf 15436177510)) (node (node (lf 12282355879) (lf 1117024657037197398) (lf 12282355879) (lf 12282355879)) (node (lf 13758931085) (lf 891800694129475616) (lf 13758931085) (lf 13758931085)) (lf 3244337) (lf 1080987063388209176))))))
set_option maxRecDepth 524288 in
private def p21981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179631b85e48c63016c31882df19a2171c00481f49a4301f406880b89a3f012c04c4cf581ba33d2316c5bf0c590d961b285a9874216a40354cf381ba33ca68ec0410131346e07881529a3312246384d1781d605b40a94d15818200f41f2808a9a27054c0ab80f9091934462da806a89fb105c25544f989f213f42b54d0f89b215aa686c26b0545342e2ba859686e30dcc1b8856a998f331c0fa4d098a62165a683c2a50595341626081b09a07322419e4d0180c202e267ac4c1035d322619f8687855a0c5a342c26b19e91a0e1b1839e8cf707d400783a08cdf10841d4466984f2322230cc5cd0c31199601581ee8cc704140eb80308b93172419d436786ce0ea232dc1bf03dd195666386668c6716e403545cb8c660e822e4c2790b2d105620a83a886db00ac0924229805603cc16681ee836f01e411e81b704510dae1b6836b0ad5061e0c385cc85e3011c0b985c885d30ba42b182f080d301a41d0422984b208a22d3c05b0b95029602d80a482ff096c2d3400780ba001a001c17f000501ae02b806a80db015c03641f380b607ca045c0750115051e03b8146829301dc0a443a180ba0e82044c07501110e7e02e839e83f3016c0fc41f780b607da323c67b0c8d175e33d85d68c6b19ec32d46258d0e18d22f0c6870bc1173634185cc8b431a0c2d046238c4a188a307c6250c1d17ee31285fa8bcf18942f345db8c4a176a329c6550ca518e632a86388cbb19bc33146378cde18da321c66f0cb9187630e86428c531874314464b8c9619a2313c64b0cc9169634285a48b571a1431340118b5600422d2c5a5002116862d080108ccf016c3334cff8ade32ea64ec081193932660408c98813f01f404f409b80fa026a1eac08307a90f6604183d8840b018c1024239810208e2118c081046108ce0408232846b020411a4c7d810231f211bc081046d026603e8098812f01f404b409d80fa0272638c07f18e1055603f815482a701fc0a94cfd8ade161a635c06318d519ce13c8cd88beb03a409145c981a201f404c8521012d048e0308122824f018409342298bea08a2192c5c906490ea603283a88c37192c30d45ef8bde19cc30b4cfb8ac2166a2eec6830bb933e6075803098ff020463f4cf784e6150a0fac05b03e933d606f8cf3882e02e2678c28d017133be14780b8999b152421845a98bd216d2052c5a90149199e1308ccc87af020c1eb45c380ae02942e186830b6a01ac00285ca8c7b036c0d542e385c60d021edc08307b509a60318269017117c62f883da8b4f031420684f10b4d186631e84308be3008c05c45d3814a170c34185b500d5169e02b85a68b9b170c05245cb8b9607d22e4c5c9014901be2dc85fe801b015c0374003825e030c12d80570006192c2f881f3001a00142e6400380ae16ec2e980028b5316a40fb45c98b92199c30c4ced81d2049603081248c67187431945c58b8a0292675cce7069917062dc85c099d309ac19e45eb80fa034c12785ea99cf19e43104c93992a12d233cc67b0cf117d62fa8c9305053396287896e99c7081c1754ce1834a0d6a66fcc73124d33762878c7a99b70d7c662c0d11989336620c80b899ab09ec11145a3819e168a2e7c6730bdd16e633985b88243016405285cf0241130e06e84c30361332615d8cb7996e15fa2dfc6850b7d18be66482848bd7012404b45a999aa17ba2d1c07d0082025a003c5eb0be2168c2d485b50c62001a2e3c5c70149169e05285c30b8e168c2d385b50c5e001e003806a85bf19cc317411f80c20b7c09340698be2192c318400380d2000c08f4cd78106104c05c45d18ba202922e7c5cf19ab19cc2e345d18b92174408f46018b521802003c0070741331603e81731989331e66a85ea8c571a0c2f545df8d0a177a2f4c6830c55067e064819f014a331c2f4415780fe055a2e6c11f00d2173466ac6830b69334e0648cca999f02046674c8d81063232668c5a90be1172e2f880a50b52172a667c271046933360dc81f299970a0c664c0a50bfa331e34185c2998b011c04b466d81560d022d7c5af0cd9330e0f389ca82b301fc0ac4cc1884212b25e0c52b0b31184e1c684608b6716cc30941c7838a071c2b54b9597822e542778bbe997f15b465ec3070b1132ee24185869973064c25a4cb78cee181e34386068b5b19e42d68621068d32d615282cc996706fc018468983360d22308c6890c2132c60ca8348995f047416c4cad8ada16622ecc4a3194516c62d885d89957069426646458d121912654c313062a0acc1194ca7994215aa652c5e30c1319ec3044ca385420a4405c4ca1805600b426c4c9f811e068c0bc4c9d839609cc1194c9b88f2047423842818502065c1a64c9984de08ca64bc4b3192b19e433d864e93af0c4c18b8081037a09c411949d186560c4a4e7c08308360dbc1ed49cb86020b2a4e4c0e9022527164e289c90a1a144c4e849c993ae143c4e749c59396272428889c499271a0c2fe46158d061852648c0ad0355174633385d0991f0a9c16541c1816202d401841bf837e07042b54c8d883a0f6a645c56d0951322621280b8990f12142c64c8581b60a8a641c1ed03ba00c2640c47d0b0131fe139823498fb070c1184c7b8afe31e62708c778cee1966343865898eb10e422380b898e711ec2c04c7181f20552637c45108a600c2636c27f0aa531ae0e1826f0409) (ReplayFast.packedGroup 6 0x6941f4863b0bce059c3614e3188ce03f41604e2f88fe1312716c6790afd38ae0d284c89c53053c70d47399c52147439c4e298eda38a436885210e7138a603c807503a2091c2fb86090575389e15682ea9c4b120c23085610b0d388e1978dee9c43159c2844e1f818a001270ec56905dd37b6153831297af035404e4007883e09cc29e4005800a001a4b6c5130a2225b2591c5130a2228fa2d2cb230b4a2f5a07cc0f91bd907ce0da826303e534760678d1c9c37113c2474e198ad60dac685c4d7006132660e18c988a770cf4685833a837706ec10245398a7202dc29d4e138a1e382e6b4857e9be713cc6f94e0382de02626fac5ad0b052c8e0b1815d164532de13f834c98b336642a6400385aa000a62bc1b503e506e60dc85a698471e4413f8734979f018c5e74c1f804208ca0fac5cf03e92bfe65b82bc95532bfc1f18aa89807053c6fa4bf18aea2fc25f0ce0b0ced2f3e02f821e8a171b1c0ca87348a0f142c2af8506978f02a40d84b99974604bc5f74b0382562d7257dc5731c052b9e649858295a302d401185a8955b1b5437981d10ee12a8633b860705752a7e5508aaf153e057c5564aa195422a8c0b08ad09543058c0ae8aa0959702a40d885e88b5314641ea400d8906003217fc2ff1af9001600780050b5117a6030805f1c250e7e2da85e9073d189e2b882fd0b11003600684290b17019402f83c6818735bc270406f80de0a12006c00d018632ea28ac06300c2017c5738b97025e2f82061c0b51c3100362c583070906018c0068c2300c22f2c70d8acb0b1602cc05481b1180604bc17f869d05aa2bec62c400d8906386c0308b03178e307c5658061015206c45c180c3027601840328bbd00c62e642bd80b50152017c00683c5179e16ec1c684f10c4e11342a28514983f0c1c2c54b038b160c1c70d846d09062b2c099858b05fe01940318c1f01661a7416a8c5715f7375c19f4acb80ca018402f8b03159611b457d4e1b8e9e30662b68cba8b17120c70d806100ca018c6268c4317563064236858b0ade1d042788c509c3702d42c58e198ada12aa70bcaf102622b0a709cb5b1c262acc030805f1c2b04a45614e1380c22d6c02f8ad696b72d6c097813516952d6e5ad812b16f938460978bf4956f018402f8acb15be04a455b4e0f8026008428e852103dd38360a781769c17181c15e4e0984f6087a703c11d16f22e14702c4f116fd380e03280630a56142a700c32b06b52fc60318061066a0ab41794aef80ca018402f8ba515de04bc5f84dff80c6018415282ee9bfb019403184cf0a1137ee2b685889bf3018c030832f05d1001e00381f49bef15942b481cc9beb0ab41894df384ca07d2217c42f0c6618fa171c27505c537c605680ab0b2a150a6f7c5750b3137b624481589bd70d441884de986ee15aa6f3c0a9014e0da402780309bcb117c1e34de381ea048a6f0cd3d0b05377e0d38443099137760bc817d01d605626edc41f06ee0f526ecc12505e535a66b486769baf15b42c34dd58a56374e2b98596882b0f1420a83c89ba315c417f858a9b9f183c15f4dcd8aea0cbc2cd4dcb8a26372c32184e09b97182c15f4dc982f205dc023809a9b8f18e432f4dc5855604241674387870e0e4c0184dc38096027a6e0c6350cd535be6b786609b7f181c15f4dbd80fa02041498dbb83be0952663c38f07892a46663806a94d3125c25b46cd8d9a01f40408a69152608fc5484bc198522cf411f8c30976b19142384b1d8ae62f0258bcbb5163a0f7c58b4bb587c20f8c5da4db98ade16226dbc4970a4a16726dac4a70b3936ce15e8db18c1e36be34085809b5b11fc2304dab8a2631ea6d4c1010579368e03e807f1b451c5e6d08716960f2d540af8b069b4f074463d4da5810601fc25084909b4706940bc4da1810601fc6344c7980fa01fc0bc4c69889e124a1b2c40b06c9318e16c85810b661a022a8c27b0aa1171e63c857c8b4b058459641cb8096026a0e4c1c9039615aa2d0c56b03960c5a0fcc05b036a16820c2c0db0171048613583530675039e073818500b217142e381210b4a173c1cd81f8984b31a461284f318c531de28984e518ee15fa6cfc1df043d36766cb80b900fe0c5a584c3e107be2c226cdc54f1b3316bc33e45c18b8202226cbc08104e202e26cac3fd0136146c2264d9380a200c2143c549050d364607881229b1f0c34138833a9b1b021c1f685e502d1362e069809a9b1318243104d87864e0ab41884d8586be1a142664d838cb213826c0c3070b1935fe0ef82ca9afb15c42c44d7b81d6054a6bcc44f0c2535de138833e9aeb127c1ea4d73889e11826b8c0d5013535be30782ba9adb113c2314d6b854e0c5a6b4c65909bd359e2278466812b02546b2c14f02f5358e1c784689ac3079c1684d5f888a13326aec1a506b1356e1bd84609ab3053c2474d578976355664a85809aa70e3c2304d51853a0d7a6a7c10d08cd353626984d10061352e23b85809a93113c2464d478ac212326a2c59d1a8714cc29880b90346112e22584c89a8314cc05c4d3f8b0234f667383488347068c05c4d3b88ea160269cc10f059d34de18d83489a6b09cc699c1bd046534be03d80751a5d34c614983569a4b34942f14d2f885a0fa2696c27b03160d6a695c593062534a603b80751a4f06540b34d258cf21602691c417089602e2668c41f0a79)) (q (ReplayFast.packedGroup 6 0x9cc2cc4ed186f200c2767c5611d9b129c21285989d9702dc2534c9d862232742b54ec98656166a763ca1d1d8b113c759ce29029e3a6e249841d09553a561b483d49cd70acc269856a9cc7120c6c04e5383420d6a728c56108b2161a6ecc327055a3762722c56509a6134472884669c6b39ac2744e1981fa36ca2fbc311062632640a58dd885830b042fb4ddb855a0cd41894d95855a0cd41884c9584fe31f2644c4cf09d126262b98e188c6b113c31a43d986d20f623b1c7631d291e2623b89fc8c6b119c23080fd08ea36ca2f1c16d02a901ee2f1807b11e9178e28d807b0a32178c1eb8a1d192a286a2f1c07b0bc63a6c50e45e38a3201ec1ec8517005e0f5c05b8233005a178c0aa8c890c69178e1ec836906ea006c0178e351ca6119c23a80fd115a3acc50544b78b0219dc3038e7d11590fae0ca84b480f73abc03d42bf9b521eba0b4cda9100d01ee227848f028a38a41e5807b0a32376c28d8517122e2214227816880f7146415f807b122e01ec7148885089e123c03d81450a2e146c22783cb02d327544628a47010e07440b480fd08ce0dec1f541698f1205a215fc44f091e051471482bf122a238441988fd0a2e240c48b8dd512163994709867706f6391215fce290a32262428b851b089e123c0a284b7148a274c44189b3146e230c0e88ead057e178a25bcdd51d8a12dc43888271d2621e225bcdd5089e123c0a284b701fa35b42fc846708ea107c1bd859d1b2a398a762ca2711663a4c51749898a36296c2278e29091e051428c8a391d8a11d423b8d6d01fa216425bc4b704de05a44c48087113d3b16714851914722214227848f028a26d42c086770bc2275475688c49cc7398c4d14ec3823a2c42760c57709ae15aa75fc0471d7b034c04b4ebb8336182275ccc9906213ade0b8846684e30c5c189827104653ad608e81d117113ace0e88db0991334242b183168c6b0f6401783d7016e08cc0168c888c13324c2c042bf8c1218d415f8eab09c53ac61bd84669d5f1114717407b865601ea756c0871a4d3aae1bd80fd08cd3aa6156833306213a9e22780511d4b01342334ea3855a0c62750c55d0a0e083c1e34e9f8a1e284a74ecda711593a6e195859d1c6e107c2998e9b07b539de1018e769d3700bc1194e998ac6159c2814c8982aa322418a4e97888a157203dc51915a2146c041859d1c6e107c299807b0171376e2b68739192a165c1ea8ddb06ea123c185856a9d2b0cac71b4d37831634da749c1d119b93a4614e83569d1f00846cb4e8d855a3a2e2bb82ee9d130744743caa10b013a1614f80b89d070bfc52d4cef853e33ba6e3c56d0b2d35be6b784e287d70fac6e384e29d0312142c34e7f8092027a73ec1d1057537a61ba8de89cf714942834e79855a0c9c1894e778aee389a73ac561091d373e6e786609ce7143c2be4e7188261312737c0d5013139b61bb84d89cd7073c15d4e698ac62742733c41307a93996287857e9cc7384c4d54e61866a397e2ba859a9cbb11142624e5b86de106c1ea4c8982aa322271bce370b3539660ca81910ff5395e502847713b539566d98a1a9ca7020c637846108c60da4728c10700613296652857c9b6336c415f478f8f1e2112727c1950f3d33e6041846108c60da467c4e4d872a353a725c2fb05d1356e23a8d5a9c9303ac0894e479a2e131a722c5e11c87119c07e826e9c8300ac0ac4e3f81fa0af271ec441017138d60118e349c7733ac2c04e398406141a71ac0b507b538c619a8e309c6706c40bc4e318aea167a6dfc5110af9365618d8a648ec70cac3b14d898a26153a6b0c6770afd339e0a2826e858318241604ca59b7e19da64ac56d1a1131f615e8d89069929fe25b816a94fb339c2bf4a6b992a160a532c1951a7d1e3e0c987ce8f133294160426f832a05920e1c1c304de08e23b1c59d0b3615cc00347598762141a39cc56d0b351cce0d5835a81871434061442f818e10ba331c1e50cc508a60748228850f0334143471f8ace0c4a368c0d51b291b0e13581848d5b143427046518602358231dc2a7062118e61378c7c87d301ec1f4809a8bf701240f745f987ae0f54227836908cd179610c855c87d3006400d8233016e0f52002c4f3000909160a7849080f702ac0568233005e0f5203ac2450dd61ce403d807500f21e241f485170eda074412385f70bf2182431c83eb0eb20dec2278e308aa3109413980b8896f329415e43e98f12146c36842458dd609142a886370c76179c3ac86ad0d860fa432884970e720f7403b8075085a12dc0c585e50bf629946e480d514fd1ab603b807502d204043564671885a12ca2a8c7590aa21ce22fdc14f0e3d179603b807500f21d6438f814f14fa093453245519a5e0fa63b184a10f1d0916375824507d2154438f43e98e721b0c39983e90ec634bc2f28d2887d31ce403b807b00ea11fc26284c70852062c1f485e502cd154639c83dd0eb2053c24784910ac211541ea841f0b2e1e3a122c6eb0a8a1ce403d80751c661d8c2168d2f0c7618e42f385fb0ce2091438f878f065615442ce859b0ac615cc4e8831102de001c53542459c6a091271bc56306211546195859d06b614942a8424580ee01d403c86c30f1e1c7c3688167065634b41224e3580ee01d4361878f0e3e059c195818b05260d6a719c6eb0e7201dc03d807508fe131426384290316) (q (ReplayFast.packedGroup 6 0x73c10d40039e6a0b047948c1f1906000c2b485630566118c546859904661554475831480070b046418dd71c6a0c4c18885f7024632643ab856108c611840b68309099a156c1dc80028eaf0c445f082c1151a166c2cc823309461554010875699070cd46eb8eb5056a048c6414eb5866a38d40918dd719070c245d4893f13f6047440b4c1f9e520b042918eb5088615a423184611c9a0e241fc8c8311d705b4266444385822f841888443045e09cc2cc856108c239341c488ea8887307c22145d98bb205b42634eb58a463ca479a83351e7615a415982b51c9a07bc0918f2706123ad279dc33705822f84221802104e23cec0b68f329e7710f4266444388863ce626284cd0946068a75ac8c3122a24fc4fd8eb5102d17c620f85f09e6b3cd416082a7021e0b3c1668be103ca085c0eb8f2908c631bc0328f37888a0f1a79ac10f0a463ca4799c38d08d13ca623f82c08bb311a41fc84c485230b040d282910ac63ca2148c2c11b460694195831106b60a442ad82331c5600842ec4f3186023542742c11d175117de2ba83350bed348e6ea8b1d1d0a0cdc6914e859baa14ac58e84a30aba0cdc7424f2f9e2a0b2a796c31b1a7d3cae1bd8e129e530cac1ad85570b313c9e2b185868b1312846ac42f98ae20be42c44f17895a10dc2664ed3815a12b2546c3370a6616624efc4851bad1d96251859c8eaf068c26644b7866e3b4c1884443888610dc05c43e988f6277a160c4b707d2289c25b82c107d2291435784b707d2282c1f482c1096e2914227814f1c52124c20e83f5021e240c7968f168d5f11dc23e87e4896f0b043ab856905660ad415384b711fa28dc45981d10eca1d84743847508c63ca423044b78eae0ad41598569058212dc23a846308c20434546847d070a1aac3578ca8951b1e343c58f26896f1d5c7958a8d096e3cb62b4814f1ab2124c20e8e1907e92a361608a5b1e560b0450d82c1118607443ab82ad054e0acc2b483e9029e35642498ed5094a0fd4086830903de2a32795c757054e245c3ab82a705820ab415a88f51196053c76a88ed02461efc184811d14e53ca60868f27870a00c2792c31b18c50fd6233817b07ea17e2685c4d51a153c8e0a783129e4311ec4014f1f892e167278ec38908cd3c3617d8e909caf12dc47a4bb5976a19d26adc1d10576182c30786430d02138c6ad85808eaf3c743ab8f17115a395c7864f1d85823c5c50d4e27866a15d47134f1b83363c6608e8b7c9e2f053c189844f1c523acc2c985a08eaf043c16789d7029e38d45f0875703ca075c78a8c6f070a119a78ac1d703ca00c2789c577040613541d285089e23275c0b682cc9e1f073c4e54f0d9d1223d2785c29f08921572784c11d17993ae62998ca31ca602e2713c2ad1d72389a71ac02b1c6917c604185f0818707440614f0786f6138a160cf0718322872123c1d10582091a2d0c5a104e13c1e60c8ec49e0b0f4465445d58c0e1752781ccad084a1ce271ec41d094d10d621a8e3c98d3053c6344f01829e3b8277fc3051bf53bf61b883a89df702dc1398db49df303740d84ef783ce13a21ebc41307ad3bd60cd84b49de70c142c4404b9c8a012c0bd42dd99320b741884d77862e35dc1894393872613a2778c26706213b561958ed49ddf10741ea4eed8852125c2594edb892e166a76bc19b0699325e64b85809c8b05dc0bd80d10135389629884a699070c4c18a801d056623aa00ec07f003a3b6a617cca9062123ae4758e4497c301fc013827080072ea460b8af1185e2fcc0018c3887d30e3c71283e88d0b107420f8dc687d30fa4153810f03ce0b3a1f4cc8317c2113c6d08e29029e12942498ddb0a3a0f5472d802f0046134413885631dae0c241f483370b2a02e42748503037601cc111868507852f865f088f49dd3017c03280a9016a3ba2775c3a50a0d23ae05982328f773bac3dd847b11d5320e6418be1021e245a775c47d08ee1ee2641c46708a611442b28c8b0a3a145c5f084e9122e07740f68c830382017c03280a91dd311341e14ee7813605f276dc313062a02046544ecf8f6211e44544e5580fe020418a4be1871e2f8263cc0a7036231e2722cca9006238d60a582709c67062c3044ca985660ad40184c8b80fe01f40bd4be19d8e322c2278da11c52053c252846108ce124c07e810d0a3a0f5472d802f004609c42b18ed707d2389423a8e3517c216044d943e999520c5405583e91c6538d618d833701720af4303861f0692062c0bc8d71019e0f0a645ce35092e3954645800d1d9e39ac2538467021a041c058841d0842070472283789d9f14747638e551c6a1594767832b094e375c056845b036205f404d804909d1395676d8e549dab0c5418980810ac63b5a71acec71daa38d423380fd1dce15b439c8ec90636264c15e86070c3e0d240cd87f29dcf38d472a4e699cd23b2272ac46701fa118423a8e549dcb0cac1ac4c2398461b5271acec71daa15842b28ec919f60c6c4c987f303360d2430f86071c693b6e50d8ed51db63b8e23b847d0fd13b860bb817b01a206c276dc5810cee181c2b28e349dab3b1c502844f1b4238a40a784a508ce124c07e851d07aa00bc13885631dae376c28b82bd0c0a181c308861f125a3b5418d8edb1166266476fc27f068d3b7613382329db7278c65787fe9db307a42744ed786563b5665483151da7) (ReplayFast.packedGroup 6 0x144439f85170e9501b62ba85730dca1d845ce8477093601b4381858118c619dc33a86070c220b6c1a1826305760c8c0da81f50c2d01b63b0849b173a11dc372834300c2017c2c086750cfe184432981f305b6318c0f88a5f1b660c8c01a86170b7201b40358135018e12ea0f9c4770b0219d432284730cee181c1a18a7100c213cc53d806114ea0aec19085ef03e51b9636f87610dea2e7423b85810cea184453c86e50aea0b6c36c46e58c8a11dc372847294f315d436c811d0d351b962b986e509e229e2538c06300c229c253dc59114f534461bd842907810fc6568806500be0f0c1f88ee8973b398c5ce4c15816a02a4032805f0c2611341e34b9d80c6017c0098021173a0a7460a821e987f017c14e8063043e004c0108c158a36145c0f74b9d8e9a305417d870d0d66047403180610f2a15cc3c18c3f1be638b46888b9c9c5b018c03084ed09e62e6a6f9c06500c601845ca4d1180c213cc2788bd0987f15cc61bc0b5016614f260acd110f2a1d3403085750e1a3054359811d1c1e148428e8aad171130562ba870d0ae61e0c3c88761016a02a4032806300c21cec226842d187e30545d382d509e630dc2c88c4a9a23018c02f829d044507e6095812915c100de01b81f91a2129e60308a789b7f15ac22d82ce98b3019403180610aee3d2c2b382f293bf15dc6ff45d180ca018c28344bd86f610a41e1428784be0a1a073c07701cd0a6602c85d080d313cc0348df285170a6414580b8869712f41a5470b8ada165c13c8738897b111449e8c59097a277c49f85130a2224c449c84cf0ae61414100870a98b324f449384290f8614944ef893f08f638b449c851118b236fa716c5370e1536662a68d991c591c2e385870718e9397623f84c69c5b11ec2be44bd9c5a15b46e384bd0b0d38b67168f630b2d38b67b1859d0ae624e42b0893d085224fc49387c308f615f433e85af0aa638b43858707088e3d5c48f827f1ec938b625184190826165c2b08f609a8b15cc29b85988cd738b43354cdf8a4a15321a5c34b1ec613221a5c70b0e0e0d2c7b185970b3609e466f80dd19b1337e66f893f1ec612042624cdf86963d8c2cd8d4506361f0c48f818b0692188433c8cde9a8b0d2c7b18f5b0b3533d60d38f5686973d7448f85610ae624e42b6893f031639943408623069a09ec7b488cb08fe1c1c385856106963dac49e8d451cba3dac49e8f5d19ea163c2ae4d459a8a043c25f84629ed315b449f85610ae624e47b5893d1cca19dc303834b0e161c1c15e80fd1ed2118c41c84bf1a8939962c08e6508ea354c4984f6b8ada24fc7ae891f0ae624e42b0818b0a2215fc3408623196e3d967b2888e9ed304043e14f658a3e24c47b28e129ecf34f42bf434b8b260c6c2b6893f1eba247c2b989390ac2062c1a58eaf12790d2e288857f0a2219dc34086590c460d2c447851f1262137c7b2c37b1b590d2e13f834a9ebb3d6c7ae8f63894224aa7aec1a70ae6158438587070b3a35047ae80071ec312344954f5f820236ca7aec563062224726a0c5311a813d6e195891c9eb30d5c0c2c26d03093d5e19880b89eab069c1ad4ed9894213225b4c2b1055e15dc6fe84cf1e260e1c76c8f0495e32da4578812b175105d603f807d014e05d2681c28f0a5e157200ec07f010202bc681801c819f033c04d4f53826a04a45604f518ace157c1764f4f895a131a27fc4ff0ad53d360d2817c9e9715dc2844eb5872e3ad279dc44f08a6056270acf3b00612d6e5ad8ad71c2a2aca7a4c07f01020c5a7a3ce4104612f860a68be084cf099c11a4f45895612420dec1bd046d2d3615382cc956b3d145af8ab5025e2d327a2cf45159204d45c04f45825204ac56e4f43824a0bba7a0c2790a853cf622b814d1e7a3cfe77784929e7b123424783d5029a070279dc10702963b8279ac5771e0a15aa794c2ef1e4f03d42b54f1781560cf2082c10500613c4615482ab00613ad61c58eb49e0b0abc7824c9f80c602cc64f4f05856200c275ac10f1d1f371416782a90061395e6378031020e118a71ac5790ad5379e07680ef0ad536ae05681b09aeb0ac41754175836205d264fc061067a0ba260fc1a3017202346ee4be188ae123a475c3290171176678882ca888711541ea43fd88420f1a1fcc00308ea0a4416043f383a236aa148cd79183d000e00183f30a460fe41488a1c87f30b040d2844f029e23ac1c481771b920acc15a8de71b590fce160800308fe0b040d284cd07f20ff423081790ad2113c2ec832b0885000e79a83f31e52000c2bd82ad17c117de2b48e4d029e17da646c91f0fa604744c64be186122a621f9c00307e614644758be0921b143c289890c983f0e3421e861308d2114460f4c838612313a60fc4cd098a05cc606cc8d08010fce29183f300062f8679a8e5680073cd45f080030ad2158c15982ad08c604342c381ef0612303446181d112290e260a784928007000c1c48519143a23ae160844f029e09c401788ea8bb33c5c2ec43f38582053c714831304e20c5c64f849f1d1d0e260018a5b17c2000c1608523183e15a415982b508c61184726838907e60fe40e084c5099a05b424984ac983f2f846e882c117c2148c0018d770bb2053c2568437099a05b42318e5108d12f8600182c10902296a475ce291aea124a3abc23304e6099c2ae45f78ad2368478284928437)))) (q (q (ReplayFast.packedGroup 6 0x4742c280b50026017c03283c30da20fc40318061187e3ba47078b8715762e445c68b8f162600e427880bd06c916160308b8b1c1e30fc77442bb86f60e3c3b881991add067624b84b48333018c02f81cf155a0a4c10f4147801a0c8408e847500461d846398c630cea0c6c322859b022f125c64d4037823a11d416987610152018c030805f03620c242f48b7d15862e4c22f819b031e06645d187350072318c13183230c66185a006c3210ec202a4031806100be051c24b800d0b0a06c42ee84750d1a0aec36c868f06121be438685e915de066c63980fd08be2df456b8bdd033a36c45f78117006d0aee3468147092e00343b083210b0a02a40d885dd17e21c4c23a819b05761bcc6498c728577018c02f8727033611d463986771c76181c13d808b0575177630d84790bba2fc4393847918e619fc3298ef50e25177618486f903362fca2c2c3210e0e0bec6fc41478642008c36483210d1a1d840a3819b0b09051e19081470b0b1be45f88712828f161405481b10dba1d84190868d0d7211e424d806500be007c00986e108de045c56c8aef02562d74089845f17f200e4241830917e2051c0628e3b0e4d051e0ad806500be2b64059802100d616d42db85dd0c5616fc0a3866717aa2f9c0b88231165608ec04446e1815206c40308a6e8dbb0194031806116f211bc5ef46b980461ae4364cec91b9a1bda35cc76108f202a4030805f003e004c0d88ab502261ae40cd87131c521cba35cc06500c22e042378bfa8d1b186c19045858642161430dc69d17e21a7a2c2c00d064216142e6c70d0b972fc439345858b0a1d8423c80230b0217342e58ec90ded172e006876101520c2437c81b10b95173633b8607015237340d88e3f0c9100de1b180368b0b1b645f886da86431bd42c2861b0e9e008c346832108ea1d842c086810c46018c03087110d6a0bec39b86890636173417943218c361d3c35a8761016a12ac190468d8ec202d4255868d0d6a0c8608e875f089e0c82346c4750d1a018c00f87111bb21ca2346cdb301fa2b2c35a464980c22adc3248b61025e2d3a324c12b026a2e0a30dc58509061e522e6c2ad0e5116162c28d6d0ebd161605a84ab003e004c08987291c521d7a0dacc4d08da310a011c761004606d42b686b508f21d3a0dac761004606d423b861b0e9d06d6011874d0ec201b623c86b28077158c2b0814f1a563562011c02300761d342b6874e807701b4011803b0ec202a403081b50f2a15d438686b303620c2478d431d88de29ca10dc06500c231042378ba8836b01b4011803b0ae21d842b68711015201840d886b5033604745be8585170100ee39a856d0e6d008e03680230d421b742bd87370aea0c2470c8aca804700ec352803b036a1d8401185810d02188c2bd806d00c6017c0cd834d04f60c2456580fd043636c20dac5750ebd00ee0da8561092e00ec3b0819b032a1a5c6ac869e807706d4011806d0075022e0e7821e80771d842c086810c460d241a6825d0312158424b86770bc200ec33f865300be015425d8407019a17342da8e871b6600fc0358bc714c100ee6948648804706d424b87610ac2015434686c90db2160433b867f0d02178432986230dbe126c24c86e10dca0c7436d8d590d72065425d8e3b019a17142df8e75028a349c137803b091a008c1ee8619196e022a011c0b500460f52372c6e51ab21b6a372ccb10d711b262ba86f4833b1a04311867f0ca6067425c80cd06991a46704834683eb2eac7088af2836b15ec03681b503ea0c243488acb0d451a460da839b81fa36cc36f41f58aea1d3a0dac06d015206c43b080b500ca018c030805f036a15dc2ba87850e6e12ac37a86950d6a066c5c18be317fa2b7c71d811709e20e6c09580c5006e32920dac1f500da02a40d8857b0ec202d418481b50e6e12ac35a85cb83362fd20dac76100da160433f8653015206c40da869b0d420fac34b8db301fa3c0434f41b58af6160433a86450612158c00f80130bd2044c54d859319363c8c37b4069881e06d403441f580da1d842bd80b5094e07d42ba8309153507d639b8ebb0d6901b62e5875f0b961d845ce806d08ee1d3a036c0b50b9612ac0368761173a15843a786b518e619fc3298cb903e91a2e03180651cf5172e2ba87070d161d845ce86e50ae6186c2c0806d016a129c34886750c8a15842dc85cb08e11a462b185610d220e2438e46918916274438e468b8d161c7230dc5730ec211dc30d87408d1715cc00f8e6906561674345815509eb02d4059853d03e7146c160406d8dca1d845ce806d09ea07ca345c561091a2b443b146498d163564348461b80ca017c23a83c506f60e3c2f7ce130e7d13d62ba85730ac213d42dc85cb0d3a127435d45cb8026007c089811d0d52119c1bd838f1c261a9a2dcc6a3093a1af227ac575092e13d437f849709ea1cf408e86a489eb15d42b08d590e2a1a7c08e86f683e707cc3a7449d88fa3d7a0f9c729173a1d8423b875f092e1b942b08d590d9236cc08086b480db125c3728761173a1584036875f03e61ad4190c4770b0219fc2d88321020207d2190c13d032607d63948d590d9100462e5801083e71d3c036c761173a01b40f9847d0d4507ce2ba86fd0ae61d0424b83430b02318c33e867506361974308859d05b614940f981f10312103424e83230c3619220f9c4f50a1e) (q (ReplayFast.packedGroup 6 0x2ff613a820496670cbc5994bf9830a166a5fac32b030a3b22335c66b0a992fce0e88d8280af016402b814097db328c1ad4be785360d7a5f1c10d08be3b425efc595084a12ac2ca8279084a2d3c29f4af98b2a10947a04af78ae6128c29a8596830b0d641ab81850b310f8657c83e115ed2ece58b8bb297ab09d419d4bd3815606a25e5c0d101392f1e2b9859a8b9317242cd439f8c8210141cf4ba182f2011c0bb4b9f81d605525cec0471cdd0266068804701311756080813d0baa0af25cccd4d09d12e46216854c81e30c9c73c80f105f60bb2574cae919852e3e2748567059d0e4e2678392971b06446f04b8b852a087a5a5c583027a16c433f4b3783be1be2599c2a5050a0bd4671835695e300b400d81129147231c45a842d11452ace041841d017109061208b37166208f4599413995e22acc5a5813915852ace099812d15652dce2b0856905d92a1e0ca8a8684c3242c288891280f3098403c4ad78d722b5a5b6c463076e119a5a2c1111d4e0dd233dc1eb02220b3a31fc5210581178e7a38b4d01d6178a121c279017109061218c270482302a121c243047e30221bac2a7059d0b7e12d840509e20dd431f82df0b9e19ea586c0df1619170e2ca8ed2800300042e144ff862608e227dc4fb09fd2c361368cd89523072411c442388460ea2325c0db1a0103ce0798f2686d70dac6c94641818e01aa1bac0cd0a9610ca003c273083e001c1ea802f0a3608ca0dcc41d06e901e603c81b88013192c3204001800200245484b0b8376089256bcbf315ae04cc5be4b09826604e409d8b4495db2e6457643e396122db214cc29916e60f8c586429987ca0f7c58540e381c60a625c3c4a31a1103de07b81529703040463e4b61853a08925afc10f19152d7610182228bbb15942b085dc96ab10b425d4b538106020403f83190ad2124a2d2c38f1911057e2d2815e96a311d46af4b4f88fe357a3adcda10eb52d2623f8d62968f11fc2314b2b8162020c03f8f4496272adc3904b0f810e0fb2583cbed025e2e82579cb0716a105865928bd302c22d52343c08100fe1a1a574c56709d12b7e2b18e2095b704745a34acb9caa1c8255bc08100fe35aa38bc32b0e2d2ac6017802d056d2a6e0a9849294f70f3c24f848c94f3143c4084901921a2404288890494eb053c73c4a71834a131a1fdc3fb1a3d2986402899f8a22202243ec87d0a1a221a437c57705e521b660d8bad05aa30ea427c3011d211e961958f030f4a32b23ecc30f1a3232723d2cf591dc91d7e19a82ad1bb6121e1b782f286eb0dd424383da8e7b379c018473785de3ca40924735865e34c2397c32b06ad0c5e11683168e5b011c0188107013d1c9e0e78c7a8e3b035c0d54185884a0612389c0570e251c5606280c9019a2b6a389c05900ba2b12013c02f004e008400c8c2e819f144c43740418082033a383c04f08c11bfe07580ef091d1be617b8d068def0f441bc440f84b613c40054005881e001237ac0bd00d51b9629c853d084a166a370c27304711b7617d820304391b6e7ab859a8da3131406e84c682bf2c3c5a9815f16bd1b2633585528d73385c09d812f175118c6318813b025e2e7a318c6b915810fbe1f786308d7304c457446a38056044a12cc23f04b20a0a318c4131d29008e0118f531561169e03c8259047a332a1d0c3b9077613321b7c0f10249003e20d836f0751002e31883a10016003c2d346a18d42267c3ec8193109d1a86350886d0322200a350c19b032a1e92349c3f50926123c274868f86d23bba346c411081212ca319c05900b60b6a30dc4a1091d185e24f8e71091901be062806f00d5180e13b81ba8bbb14ac28145d388ea3a1a028c05103dd16e6681833a8b0b141c27ac3b3044513be28985c68863043c65a43f58aca123c24983771ddd0fc66e084de873703742ae438998de11821a7c3b9043d0aee17a8cb4850b0bd4683421b89e613bc62241cb84b6387a08bc22b0581022e0668ccc80db015c2e94037819a0a14218861d0c05008e09a812f1691003600680370e9a1a8c36f832100461d84054806300be01b4045872d03622b2c0cd8aef01fa2fdc5ee84f10e822bec6fe82210e961cfc0e78dca811701b400686a30642008c05a80a9022e17a40d587151d92129c227814f07ea0e22036c0b5064201b4011800d006e1d843a686a308fa022c2cd84a70b321b7c03280630b721c540a783130ace142427a41b5871a072a045c74d0dbe018c02f834f01163a1a08bc761001a1a8c01b874d08fa0e6a036c00d006e0c841848bf10e2900de2418dd70641003619080371bae1d84036800d006e0c84011806500be0aec08e86b30b0219fc32981170d3e0f1c7768ec8822f1d84006811d0d6601b408b803705a602d4054806503620c243508bf3043606d40ca84a71b661a5c34f80fd1c190d9660b82d5187101b623b806c85770c8400682d300c200dc5d4830900c62e5c02f8ac900ca2eec0118761179a0aec2cd8bcb06360d3c24d8b9f18c61a4c0bf42bb806e0034169806117520c2405a84a7089e30fc60a4117806e0034169832100461d84030869b08f204745d48dd70de6045c1844037890600dc35541478636166c24b8470806f003419080230ec200dc0a386f3022f31cc33a8645022e3b2436d419986363b6a0a3c00d006e051c15d8365033230fc28e8ee886cb) (ReplayFast.packedGroup 6 0xc8217ec0b30152018c03081b108fe0bf4169833f0bde0d945d445ef88f61d3a17ec711015201840d8847f0316018c17482fd193e0c6c2308e8d06f60e3c5a5847b0bde1d025a5cd3f0e6107d6054806100be07d40d881a908fe043c09c41f595d61cc405a806300c2017c56b85e915de11fc087876103362df45a5874d023a11bc38681f505d237fc2c984aa969701843b0819b16fa017c56b847515de018c57282d51696160433f86530dfa1aec2378cb885ab0b5469f4bc3821e119c5d9c56905992d2e79682e895db018402f8aec9673335463e4b35890a0032575cd7d0e6202cc054806300c2017c6fd833f190e1d8438886b50362066c5728aeb05aa2df2590c06500c6309258dc31b00c601844364b1788fe2f32579c38d08cd29362278c708df30cac72a8bf48cc7129470d45299eae2fe20b1c5610906354a0b0c02d003e23f433186f881830304579415d80fe02e2060c16102c6057459040bf817e2ce40668b34817f02fc0608c2c8813165c1a04009949a0024204825f0a9214a2585c47f08d12ba6637846695a30e9474c4aab8ad629f622b84550061297658b8bb316360f945e14a558b3212b2526c4090a9210ca4cccc0717fe13cc5f242b18b36131c15884c48d0701ac375803514c518b620f83d48aa3054407dc45701f50c2e341862d1a29061e040855080ef01dc0c340f7861603da002c0bd000924561958310922701ec6a4473d80be010c39e490b94aa29742868a4c92072304463850d117906166e6832f05ea061247ec2f7196923b62b4845108a63c5469c48e78ac6159c28248e195e217e2465c5750942166a445c3391a8921262298112906707ec11047bf885a154a3d2c13115551cd668e82548dc307540f080308da31b440d484c68ce703dc653815283e307c44cc886903221ff20e4c5670ac615a40e481c30dc21412158c0dd0ce503c615880f08e2f079c57446f58e2e2b2a12cc0bf04b1022e204808a8dd300ac37443f989b60fe2001c4db00050a4623f82908d07101434146ed85f61cd2375c0330de900a65688c36803b00a400e409982e602621fdc0d507f51ba600b8f3c8bb30a9c2ec466b86623bea114c0170451007600a801c8c8f0abc760454f9616088a293c0d11c0513de2458e3c89670134659404f8226013c6b942fd8ac2387215bc10d020e342a13ecbd5163907c60f88193033621220f8ce4f0fa506762c186770cb236cc75584de82cf11f45358cb881771efc0768913122e02ec0b38915033a3754485850f03e1067633588fd02ce245423e88ed04fa31cc33f8653033902ee48b88d70cd623f405d88e102ce245413e88ed08ee2b9c24b80ed122623d403d8f670636351c2cd427d81762384335864711f9098613e85270a9d03b648b854502ce245433586e90dda0bf41308c170a2615cc48184cf071e32240ec81e918de15ac23380ed16d2044c16082b685fb23b40b389150cd623f423b857d0cee19fc2f0865309ee20cc17e88e70966235a17ec167122a19ac47e84770afa19dc2f0867f0ca613dc17e88328c8f066c3df44f78cd623f40b3891508ee02ec470819507d612ec24b842d11ea386c473844f028a0e3472144b382ce245433588fd08ee15f433f8653085a12cc47a84971c510bf6335888a82cf310c65d40bb922e23b433588fd0dd21bb427b89150ada059c46b87a51d920bf424b88cb0f7e02ec64d88e70c8e193c65c863f106502ee3df866b11fa02ec489842d02ce12cc327864709ee245447686271936232a27bc8f509ee235c244c5690ac23b2424489d089ef19ac47e88ed08ee02ec37584f704c229f424b8c9694fb15cc76488d689ef1bac476866b11fa11dc05d89130afa19f433f85af0ca612cc24b8cdf09ed1bae3df80bb122619ac47e842d11ce0e3423380fd0dd6064c419888b8c7e235a375c0bb122619ac47e88ed08ee324c33f865314fa12d432e84971b9a232a373c2fb17f1197608e8b4a89ef30fc2ce40bb817607c628b8902817702ec0b3cc4d11d902ee48b8cbd122a23b433588fd19b220cc37386eb0dd21bb46718dcd1baa232c4858e730cee19f433f865d0ca6341c24c849b1a1212ec05d851b111502ee2f0850f0a8a235c1958e690b3a05142928d4102ce13dc05d808703e21862684c66b11fa336441981930f7d341e33588fd197a24546718dd5121639cc33f865319b220cc65c87be99c732f448a866b11fa1ba4376849711ea235c252832b194638cc1ad4cbd988632f266cc66b0a360b0446b4ccd894a3422661c44906cf0f241b383c6995b120c6bc4a7d94fa244a649ca7d0af9313633588fd08f21efa0e3c1c7043d310e2b68916988336146ae4bb5976a15f259fc337062919ae59f866a9857366c2bf4c179226144c6154a7d8a261474481466b922e11fc60b84c5085219ac47087bf11da29f461fc32b11ad29f648987390b3a2f1c48a852504c23662335c4c50852305c33584c50da21ba4376867314fa371c48a4a7d8dda1ba436884c50ce6374c60b8c3f04c229f261fcd37098d30e623d8e848cd7244c39c859d178e245429282610cd530ae28f8902984f09ec71d4c179d5e2cfe48b84a111e92c1e5fe8c6b062108fe6158b3f047e30ca575cb0715d530562ba8f429813036c0d84bdd823a0b6a5c9c11d0ba91ab66e786ac95cb2f745c9812f15c9))) (q (ReplayFast.packedGroup 6 0x188c000811b015206c402a805f080a0d3438a840f03f22d8a03cc05500020c7c14b847503ea1cc417b82d50df901de253846f0c91015600080290e6202a4031805f00ee1d840d8819b15a604ac5ab8035821e0032000c06300c2000414b80a9006a2de423f81b0806b1cc4044829680031cc414b808900020284051807902fe015418f857b00520a5c23a81f5027e19fc2d8813d006a01ac2da862b03ee0b4c184871b18c60a9c18d8f230ea904fe18f8d3b052d000603c8055063e02a40328061000201dc3b081b116fe072c6408ceb0e6101de23f829680031cc418f829708ea065c0c680770001031e2d6858080f3015418f817f052e11d4032806100be2b1406387410b021a0433a85db0c8a04fc23880fd081a01e2063c31f052e11d40a085db1b5d01e6030805f00ca2b1402a80290e6202cc054818b032e0634005807904b6099455f8ac1159e155c124817c80ab0a5c39880550113066c23f876080ef1604340862304c6096c1a34055863e0a5c23a87310b021a04311867f0b6219f42d7802902b602a4032806100aa004c09e8141006a12f45bf81b1098612fc2578bb9177a031c2038641085e16d42db85bd07ba16fc30e84330a2232dc0448261163201dc2938b76897b13c414b80a900c211fc0d88b84863f05fc14b81f50e6202a4032806300c212f418f86b308fe11ac3b081b10e9a0bdc0cd8e070e190c7e14b831f03e912f618f878288170dd40e781e719ba1a9a014c0a9035205fc14b847503ea1cc4032806300c2017c241847f08d61d8417b80290e061aa43a08783023a066c5bc8ab916fe38ec3048499039500a614b847f0ec211ac24180a9035207d4032806300c20bdc014870d0d661d342858e0680530a5c23581f505ee1cc423f8761015206a40308029039e079c66e873f0d4e1c0408e819b14dd00a614b846b005215842b285691b7d00a614b84750e6211fc3b085810cfe194c0bf840b0d2e06541f58d3f092e0c6c352848d0052167435a440b852e11d4398847f0ec2018c02f819b081511b62b4846682ff07d40bf82970f160c7e1828b3482ff05fc14b831f15f61d3a18fc74f0ae637f439f847500c6019428385250e96144c2c186770cfa19642d784bc82ff018c03285070a4a0a5c23a85810cfa16bc33b865902fe2bec2b98dfd063e11b45f887190e4612f6032805f0a26137c25e854c88db0c6c23a87310b021a04311867d0b5e02cc031805f067611b434881f50af60c2439881df09d61dbc76f86ce89d707d42bd830903be073c39885c70006144c36281911a7d11b60fa857b06121cc4031805f08d90c7e03180650ae637f457d85070a4a07d423a87310b0219f42d7857b00be3164184831f08db1ac43538d8904fe09ec6cf8698863f11d423f87611db60c7a205cc27043d0c7e75d873082ff0a5c205846d0636316423a87310b0219fc2d880b50152019403180610d6a1a54388811d063e11fc3b081b10956066c0a08b7916fe2e0c0bf8e3a88db0a5c23a85810cea184435a846d195e1c42236c4eb03e9102e14b81f508161ad423684eb85ee11aa236c0b300c20cfc388811d1761102e05980b500c60194283853f03ea15ec010831b18b20c24394863b0466077c2e6429780ca017c1e384eb00ca018c14b840b08da15cc6fe85070a4a1e1c3a286ab085231cc33e85af0a9a144c3b544eb852e102c2368dd70f1511b6059806500c6141c05a853e852f0a5c3bd440b852e1cc4032805f08162bec6eb86a90f060f1c17e84290ec2066c23e8d5688170a5c0fa806500be13ac3c286b5078a0f1c17e85d10ab20fbc05481b10ec20a5c398819b081611f423c874c8817019402f851515ba2fec6008beb0816072a14bc1f5052e11b4275c2fd060a0032236c2971bae2bac3bb82971bae1ad414b8dd7016613ac05a85410b96375c03180611642197c2368b9b09e62f42236c46d0e9d197e032806300c2017c57e81331729172e286879287e313c455e429795d61b2439880b30152018402f86b30ee20a5c32f819b0ec20bf41518c230c610a5e02f806503ea0f1c21483c506f613ac0318297043e077c18485cb0f290a5e13d82970f2217bc1f885528cbf017c03283c7016602a4031865f043e0a8c2ac82fd0362266454584ed1509197e3b886d500be01940fa83c708520f141bd86b30e6202a401081cf00a20b24271865f0cc2194c3118cb70f220bf43b081b109761b66030805f16122ae40968aae8d931b6436487670a2215fc33e85af00ca017c1e384290d562bac2a68525164211ec39f4aeb80ca017c66346c98d921b64575838f0d4d2bae39880a900ca0bf43b081b108fa066c28a8bfb09e230123b3c06500be331c3b746d99e561b26032805f07891ae63c08c770ecd187e28887668bdf144c28687828a1315942b0806500c614222e6c297179d0c86288806500be384c68886c885fb019402f8f3683eb07d4355424984920a8a0fac2fd03ea1cc4030805f08d604e435c80fd0642173461c86de8b9b1cc4031805f16710c86030805f027203f435c806300c20c8436c86df05d231cc18d8d3c86430af403180610c1e181c340861f18e60d2437e831b05d10bf617e81f5064211ae23f800c86432bac3a685cd0152018402f8ad700ca04745d28ba908d62eac68283c685fb2bac3ca81f500c2017c17e8ad708fe) (q (ReplayFast.packedGroup 6 0xac46e3469183fa37da345cc7f199e167a339cd911dc10a8615082ed9eaa130a150c2a105d903c600385751cf203c40aa42ed85da130c3b2466986563b34764466189121d8c246465f86021cbc772829b0355145614d85148cbb069c26645e3834e02e203cc079000f12840034079865637b403c82a706021cbc7728d7f051a178a069c0d3013919460e784e08003000457441878002061a0aec00102b914a600085288c9300045554641800229f230fc0010df10ac600082b08967000425945f7800223b22f7c0010dc10ade00082b68bd3000462045db80022fe22e8c00119dd17360008be28b9700045cc45bf80022aca2d6c0011a15162e0008bec8ab3000466b436b80020daa2abc0011619090e00082428a9b000479a45278002353228ac00119e1142e00086da8a130004396438980020e22279c001185d0a2e000828a89df00047ab44eb800233d2261c0011a8112f60008e1488db0004475446b8002395a221c0011a4510d60008f108867000475a442f80023a3a207c0011e0910360008c1e881700042fb43e180023ae21e0c00108690e7e0008f14870f0004654437d800226221b2c00119f10d560008386864300046cb431f8002367218ec0010d850c2e0008d20834700040d143078002350a17ec00119e50bd6000866885db000465140b9800202e216ac00118e900c60008030852f000463742698aea0cd47308c031c4a1662129c51b000509261b782ec83f3000479c41f58a420fe20e5c15308ae19ca0cec4a10c36110c24841859a8e028209ecd13092104e62ba8001065e1b9a085c4a31c5504162ba8b3281e700042ba8184816b143c0ce40b381fa0dd2054c2b5054e044a051c0010942369415880a18942165a044c0011e5d019608e8a76800f3b242b0832b178e167471b848d0ec614640034063823a29ba030c4a1098d017e0b681a8804311bc185401f8002042c082401381be09a2006c0f3024900161f08aa4800300040028307000a16342418005800200140108293016a02a4032805f0026007c5e1846b001a11846b983c1034a29c4256843d1b923b9407c401f80260004032805f060211ac1e2401380020084149829d071e0e34291400580c20224009801f000a044c031805f08d604e2031c063000a00840008293053a1ac434c869b001a028423a8aeb07e61a9a044c0630026007c0028113001a0084000829301121a6405084751ada1a92050c69b0026007c0898e8901450226031800100420d54009801f000a044c044800c812f11ec7af408980c2017c04b86bd0dbe3d7c0808088812f11ec23f81f480c7004c00f8005022602a401080010526025c03086b30daa1b1c3a686f30202298c043873b1c1e018c17d851d0e1a2ab456d40638d660084000806300c2017c09c85e908ea062c1a982e917261c32002c02100020a74032806300c20c0400282bb0ca20b3456f80a10d661e443a6870d0ee217a408e85ef06a62c6c5d840a180420004180800505a2018c03282cd15be073c5a686510576072c050835318762c6c63d8700814317a434f400580020c04010829d016a02cc09e82850142277c2a087950396315409e800100c60184725830100420a141a989df0142072c00980a90042000414980970d6a017c0fc8aef167a001457a41f980c6018402f8ae4800b0994002413d8026000418080a900420a4c04b806500c2017c09e86b30daa1b1c3a6870d023a2e945618b1500661bac04385b70e7616ac1c68ba302ff0d8c1be413d80020c04010829d04f604f423a81f90d622bac35383210a261aa4345817e83f311d40108001053a018c030805f08f62b5c37e874b06a62bac39f851310d904f60098001060202a40108293012e160433e867f0b5e16c4329813d0d3a1aec36586fd03f211fc2c58b3b087a021c37d41f9815201843b081ab19720c74577413d80020c04010829d04f60194031813d0d622a6422f87170d4e2a5c5478a951b1213bc034c36300d104f607e8001060200840fc82490002018c0c58353027a11fc1b2424980c2017c23f8ad683f3004c07e8001060202a40108293012e018c030805f0ec206ac56b8ae515de117c38b8aed06c607e40c98b7d164e050c25d811d00660e7a0fcc02100020a7413d86c50d7e362429284f30ba21b020fbc47b0cb907d6000806100be04e41aa8ab48397079c000829d03ea072c30f81f58a1e144c3c041cb80020a740f3876e80431e2c0e5846b001a0bf4032805f078a0dec031821f039e007c0098021071e014412981f5022635b423185090d7233743a841f58002019403181a514e233845ef850703ea12847008ddc83eb1ae466e877683970004031805f0602088a03bc0770599065e23682ce831b043c2368d3882ff1acc61586b0823304640c48c62827f01dc16740a396921a9a050c00105ea37e2044cb090f4a1b6203cc2a7122901de2b4846280ab043c233403595aa2dec0998bea80533a04240856108c50006000802900aa043c01a869e80ab11ac14b403582fe0004354840b063d000614b847f00aa1cc43b0819b015206c40008029016a003401a8b6d00f20224227807680ab1cc43b0819b015206c4000831f00520a5c23a800d006a01e46a5867f0ca60224237805509710226032805f16062b6202ac31f0ec21cc40cd800d005200d403c8d4b0d02) (ReplayFast.packedGroup 6 0x294a078c0c70a1e144c6398a150d02188c344831b180625e2052c0c70a261b2c07880a513c606bc36f896a835f144c3ff899b18e6064433f86811c7616c431183490636097437082f711fe04046d8814303a6074403740a5818e144c07880a50e06144c3f581930d96056c0d68f5f11de0bdc54140a5818e144c05286df0da22612052c0f10406031c28986cb02b615dc169875b035a029430482a505ee1b6417781af07d20dbc0068c1503ca075c0848001071a0fd44b046099e261bbc37887c111c6064c63986091c7619fc34084970936126447b86530c46246c6a484bb06921b3c1ea80cd04ba0f7430c40a58a26143c05287199ebe1f52052c1950b0238ec30486770cfe1a0424d84990bc2194c3118d29097632c4066825d014a2a02381c6df12b91be62b4840f07330e446a74161840615dc3ad8e390a0a159415b8463075a119a078c0c701e2144c44040f1818e144c3ad80f102721b7c4c240f1818e144c101857701e21d7c4a68161018e144c365839911ad1b2e36589e308f61ffa365c47d08ee1faa1ccc0c70a2628d40638513102a0e644fc43e984061d6c36a822087331d6c2c086810c461a2418d86f9039e36c407e83e912c503c678985770eb628f4500881d136e11dc2c086810c461a24510831b089e0fa437c81070965031e06386cb0732292c38189a501e225c2381c0c70732292c4f6875b0e051c46084803087331b2c06385110732290438880f112d91c46288839913d2031c3888a4087330e640638a0b0aee11fc0514359864e0d6238bc2d509990e661cc86df12e90e664f886cb018e1c5c38c8399108a237404b87ce87331b2c38b80c70e320e6423d880c8733031c23f8f13040615dc3ad85810cea1a0432286230e360c6c08a84631b5a0e4420789c905e504562bb85650ad23d2c1798399022a11ca38dc34910ee06444064719840615dc15282f70db20bac78b81a9067a33a405b827916ba12b471c83b309911c5e2bb86cb018e1bfc38ac47f1af235b402780eb07ea379a37fc2f70db21b8478b81a919d20cf45ae82791c720ecc1da84cc8d97031c3ad86cb02721bfc4f689a50e0728342ba84a10b360c6c19c870310111bfe37f851113d2031c3658711941214444d085750eb612842cd831b06722014381c70318e6062c69e46cb8dfe1b2c525470188fe1c041c28d728dff031c3ad86ff15ee222c0d1870314151c3616a81f88e070b5476c46e7834a0bec1ac832d0dce0d7a380c47f0df91bfe78980c70eb611fc50886fd889e0fa4323810d08d51b9e14d82d50dce02e2243c2ad090e0c4a373c3a71c560bd471c4679893e123453d8e2b07a6399a063c0c7144d188619a8c0281f7053407d41618aee0a943ad816105ee080c7a143e9889e191c2338391071a0e143748030818f031c1f489710c42376c5254621829e283229bc5370a6a02e2063c3e9018e043c47e40c7818e18843ad813912e9196e753865a818f18844b686210cf2251c35786cf040618843ad86e706360ce405c88d700e63a1c0e7821f04f6031a373c6af0c42235c37389590f8e1be66a5867f0b623c4c101875b033638ec13d821f00ce01c40a0840f022a21ba373c1cf12b22a846a546e184060ba42bb8d75024919e64ba862187d2188419385110dbe1b82310c3e90a221b9c1f4875b040618843678d951bb63c4c37e462187d21bfc10182ad101a1be40cd83490c4219e46a589f08dff080c3ad8f1313521b3c6ca8ddb0dfb0b0408b814b0bde02e437dc07317151be618d83130de70dbc43746e78dc20cd452046e19806282234bc6af101a066c69f43e992de1a5c5148511144a1b841f446df864e0bec73b43e991f61fec1f488671ebe1fea34bc6970eb61b7c17b86e701e6292a373c873134a0654372c1ad15051b7e34b89050dbe21ca370c2f70db11b7e24e88088d2f21c44b785110eb61b7c17b8b370db21a5c0798a408d2f22e44d0819504fe2a0c549869719091b7e05d86db893a201a36ccc8f03ca2cdc156875b0aee080c1778229011216b41b88f4a8dab1b3c78982030aee01c4039840f05d60bbc19c8d008d9f0e9c29a8e38835f3c4c10185770eb60a9459b82eb05de3c5c68d81af067a33a413c8b5d043a38e42d183b5073e03a40af42bb854a0aec36780e905dd1b463ad81388d9f0e7c14246cb8a222902364c1a717cd1b1e0c98b548d8b0a2c67046c3854e0c046bf466d8cda06aa360cb5f0bed1af60878b5f0d791afe10083408d7b17dc23145e9834a368c2f48a708d77238477746b986de37b235ac195010e299a2eac1910ba907ae6ea81eb16391ace19585751b9a388c3ec8d868d63064c23c8b928cbf1b942cc407980f2197a355c4a10da11aa614b84628d4f113c6b6861b0942391a352cd6d09421bfc027469f832232da14ac5730b5a15aa0f5cecb0675076e233819708a611440f581db00610a26144829501711a5e05581ae8a7714ec2ce4021988a2cf46288c49175a008461e43e5815a06a20d0c32b034a06841f2816d1cd2274418a8563030e16621f2c4630ac219a21efc1a1094e061c0a7831484a30cac128824d1c0205bc18a40f981f21a5a002c00515520f7c1f28aa68d3b1c84277469b82b205ea34ccecd0b351a5e6a481588d2b05640bc440d89460cc42064589829e31a433185f88adb113c2c442b18ada))))) (q (q (q (ReplayFast.packedGroup 6 0x1774022875b0dc63cc4180884f053a190c0eb81e50dba0a5c0d580ab089201cc35f432981560ca439946db84660d3c05c8deb01c11afe1a08223054e0d1a321c21d191e1afa2eec51701761b6c3738871008a1d6c32185b90bba356c41346e78dc61b9a321c643104d1b6e022875b0dde14ac58e86e1063616e42ee86f91ab61b6c357c6af144d1be644f88b314ca1bc623b88a68ddf1bbc52345039ada11147178b47095a33042b085650a051bbe462864383a239f47448a1d0c1611d43218f071ae51b9e52386dd118a28e43c48e888bbb37542ee844f074e129a371c52b0dc22c7236ec29d0eb611145a78d030aba069c36e45b9963a111422185b88dc31d6c14e83310dbf0d3c2ae416b97ae05aa36ec52d017107760ee82968dab170c6b646098daa18246b646d582a21b5236dcdaf0c46268c5138cb110e11b562278e1b0926127c35d469790e23d7c403462f944e1b6c4384619808a24c22efc15909421722226ca1912fa053c153827083b3176c29484eb17cd0116022875b0bbe07640f482971aa611d402285df071e072c22645df808a13461c781cb09d209a42b2847509a2119a2e2c4a3035201cc1b345438c362582268c0fd1b6602ea25dcdb311ad11360e78e8701750bce2ba82f303fe197a218c38f08fe0faa0e5c1e703950fae3ad826907d61182211c47f1b5a09a41f5c45108a60faa203cc8f13010fae0f481d9006109a6274856508c1072e3ad84e9171e134426982ba829302ac05b844c80df0b044c04045829201140e5806f0aea2e1c222875b0ba21574261807308fe0d9a0e9cca11bcd072e523806f008a143c0e589f7102611ec129897a8397052434b804500de1d6c5a783e50ba211145a7855d17a6150a0cccdc30082027404f83c31e16006c211416b9b8601041e4414982d601bc0a4819904d225ba0ccc16b00de0524022850f04d225da0b5c16b144e05ac438816b0d5e05240cc81898aea160433f86810ca6188c0c441998d2e268c0b5c0450a1e28bc0a4850f008a1b7443c816b00de143c022854503a6066417b82a5166e389c28c89610aea132c0e583f483a73d7c407416b8a1e1a5c02287d1108e11f47af816a83331df43de86e301ca20c20b5c8df05ee05aa0c4c3eb033232c20b5cb371c4e25220a4c431145a10c434b806f0a8a26a43bc8775101a039443b81d306362844601897481cb11f42c086810c4619fc32986770bc2066c65c84bb1c760d2420380cd0312097431786190b8a021c75685df02d603940a444318d2e01142878813146626bc0cd86d512220bdc21886e48dab011428786d51466204c23e8f5f10fe3b1450b46dd88fa11dc3f346d9870a11aa027c04f1ad91b56287804512f51a5e03786970da30c9c786409b802e026a34bc6970d9f0cbc4c046979e1a01ba344ce1b083a170a32ecced05d118260d781128b87113c2b6ca9b01d6124a2a6c2970ad513263ad80b9034e1322281c52d0a05132e227856a87671d6c28285070aca135c26a82bb07650fa62b282b716d90ece3ac83ab08c90d9614b854c869f10ec22480b8868f13ec2ae433d9bca0f0a199c33301710bae0d783648577044438841af8e0e118a079c34f0ab9011603782eb008a06bc1018115088a340c07985770eb60aec0d18b4e85eb068c6af42bb888a38bc38a84ac822b14b41d38506808b1d6c17d829d0a361b745ae804505f6080c2bb8f13057604540f742eb84061d6c2958dd5163a0ce428384211e1602e2079c2030aee0a9417b86d901e60baa0d7c9b5035e0bbe17789e708fa1fba177c4771e410ae61b7871e835f06bc18d8a390b021a0431186891031074e34b8a2c835f15dc101848713010586227865a822b00ac1578f4281e733a419e8b5d0a5e340c1d98e38818f35d409282e8814b0bbc09280e91969025e1c2803080df031c289850f0eb6029404b89f500de0454079890c822b143c289881108f6045443d810105f636c44bc81d1064e34c445f411585f611fc2f4406f818e143c289809713ea0294408847b00de243417b80f588fe2a62037c0c70a26025c28789ad13ea204463986810c4619fc2d8847b01ea01bc43d40f5818e144c04b850f014a25e450a856d14a503c616a865d0171025e04b80f102b6080c2bb80c70a26029407a871511ed03d615282f705de049407480f5168d025e0638513022a1b7c4ae80f1012e045436f80c70a261f2a08ac0f10572056c2bb80a5018e144c08a871513b904560638513014a03c415c815b0aee045423d87150fe904560638513014a03c415c815b0aee1c5438c80f1018e144c2c0867f0d0216c431187f500df04040c88db11c760d240a181d303a2097403740f181e21b7c0638513014a21043ad86e681e3031c0788513040615dc4ae875f140103c605280c70a261d6c078884b0f4231cc3408623022a20d417b86e106360d1c13d8b5d0daa1bfa08ac5130aee0ae438a886081e3029406385130eb63c4c078847508f61bf43fa40f19e26080c289875b0e02058437c899508fe1d6c38085770a26160433a86810c8a188c08a80f112c504560c58349063604544378ced08c503c6243833305aa132c2e182f4814b031c289850f0eb6029451889f508ee2044078815b03263d7c48682f70dca03ce0798a5281e3031c2878513014a204451889f50eb621ec07889ad0272) (q (ReplayFast.packedGroup 6 0x88a133c52b1baa0cc417e855c81e70efc0798267156e0a9c221827c89eb019c704427d8dc211fc2228b4f1d5e0f940d484ad01ae3c2c22784f9078d099e07983bf13021c842dc40938126014a079c0570c6a0efc079898083d7099c10e40f380ae18d458e852b04fa0cec2838d03076215cc29581eb04fa1c8427a8ccd1ae6174430c80f28c6b0b041e4454d8b5a153230cc1d703ca0b2435445f7956e1c92272c1cf05923ac427245d385760e7c16842a5854a02962bb82f7040602922e2c5671e1e13821dfc3bf16be043c2fb86e108c6119c160847508db0dec23643bf877e0c042d9c05715390226180856908a6114404443bf8b660efc29145b380ae0f260d681f115110efe23f843d071a35e41df83c9139e168c200458987220e1415d8297168d13ce4c086a712c111c644c8a6d107e021c4a9446d80ae160c33b865909be25ba1f5c1e3052608921a5c32b0cbd0c360d28f4d01d605e20fec1df06ea0a9c23f867b1b8a11b423085ad070a0aec08ac1fd0b89015e022811500ae0b661a5894080af015c08a804505b20fac28f82c112390b662e98057822a015c2898618822b015c28981dd164613cc5138a0b12de0c342888115100e11f464089eb1b5e19d408e86230b661914238847305b20b6c24b849b0932098c330800b0502268a279c30d0ae6282c31a84a108ea27ac2cd8807023a3c92226c4d5074a0e0c22a86f683bb0e3c2e980bb0d220772148c95b08ee25a20f6ca4b0a1e294a02bc1ed052204543658057071a2864218c4f30175015e08a82910d9607b402b80bb1b6603f452c8a190b1225f20f6c75b00ae045408785f708ce0e441c2842f03ae077c22641dd9b663a1c07e81cf08ce1594274418d821e063423381ed03b90a4608a8045127a045440a804508fe1a8408a857b00ae1b841488309187227e2148c11508fe015c21882910eb632ac223843914b213bc36285228dc311fc35e46a58ace0aa415583551ded093e1278d8a80af015c1f585d3871e072a0ecc30103b1015e02b85d2872716b42654057822a011449e811500ae011423f83930dc21b9c350811d08f629da1c9c1150726015a350c1230bea114c23140578d4a045436586a1146a160433f85b10cee178408a819300ae26c4377cd2901c91b9e4f6850f13e91b5623f8d731af2113c30b8e950da91b8653c88088d4b045452c83eb022a01e44be46a1822a2052331c02d07a907662b98af703b1174e08a8880819f198c28880ce87d71a842e983eb08622c8a350c5d30a260fac23f84310c6b291c0518a0a8ba70fac08a847f14b21a9450c439388fe0e4a2e2c22d039911b62368296872729640518a1883d307a41c940a38ae6028a1f5c0bb0d4214441f585c5071e18d450943eb8b8a0e3c26784e9039e174c1f545c58b8a1a8428986ae8b8b171435046db86562f1a350c0bb022a1b2c6d7860f0d2f22046d488148d2311d41f5466390f6143c439465b81fa359a2e2c5130d2d13ce70c8d66899306545aa44b988fe10542288dac88db08b43484449877a088a1f4c4190a7d0c3608a8a590a26291a0edc10f03b60e441c281df085d0a3e0898031070a000208ac51b022907e62368980833300b400b84f3045602e208ac1150332145c1f486e70eb6111423f81f90a660a3c2ae426b9aaa12e20ccc3e9022a09ac17a851703310bd62228e2f08fe17145a74199822a0fa43ad82f5033214c437c84c9054e1bbc5a28663199a12940a8855f0b3a352418683d3073e00c4044820d0399066613581150a3206b432d8449053e01cc0cc80e08cb704541f482f50eb61324377844f168a174405c84c3066e2a342ae8ded0b3a18ec2af848b02a208bc018838508c20ec41bc42f584d601142bd81ad061207c454142a18612153a135c51707d20a7437c8045022a0a8417a85190eb61b84350832b1daa0d6c5e5826b065229340398f0b0cb619a40aa856300561b6a32dc9130b1e196c64e821f0566081237cc43b0a621572377ce9f14151b863ad81bb1d2201cc26186e08dcf0b0426442a1888a1d6c14e855d0a6614c415046bf894a0f4c1d184268d430454264cce512ed0a8626485950541162e18085dc87df396c1f783c487d3145c1f44551945a141623e880c87d30454528850f148d0ece15a855085eb3cc4180871d03770a741128223037609d41ab426b8356162a08ac0450eb6045417a857304d60b04546844508fe07e2135c6e3163a14ac2b9875b04fa0cec282826b07d2157217ac1150eb60ecc222847f05e917760878bc3059a16161c8838508690bd668182f50a5a0e9c7504503853a3a441a0852f0402161468143b380de04562ee80450d7e140c35083b3163a14ac785875b0ae60a9c546834f063e15741068114876701142958b1d0ae609f419d83b31a051a8658e852b1e1615cc27a82a7151a323c5a6831f13ae33345cf44f5963a14ac13e833b0a0e09ac27a8d028a0722142ee86bf0d4201144c086e7054e11143ad847f169e140c1f282c90ba235dc0d48a4d068e01cc10f4009819a0022350c6bf0bba01144c086e70dde0bbc0d682a71a4a36bc350862306920c6c1888313193205146c8816501fa0dd40eb8d33042e1d5c2978759150e2ad440146ef8d7e26d2373c75b054e323c5a686dd13ae03ac29782011dd60e7a36ec33f054e323c69983108d7f) (ReplayFast.packedGroup 6 0x2c4c07b81d70602174c0f381df1b720204511844d0a45140e1ae863b09ca08ca270c1e7039e15f433b867f0cb2194c2e284e1145a19c44e644e189c2292a1e2c7f915ea2fdc0978bac850b03dc58982850602075c0f283c886e714442898a40850b03dc10a8b13058e02241c282851b020d7e13383c4850b03dc2418b13051a02241c282c7042a099c1e181e703be0f042914267874a0dcc71a40f786020a1464782d105962c4c2b185670552099c39e80f7053a213c10e8bfd0a0614ac56840f786020b4416585630ace0aa458982670e7a01cc3528569191e03dc1f485db066214a41af83a307c605cc2e6852307060f341bc440787a6129424640f78a120c0464782cb05520a3416885630ace2c4c133873d00e615a42c283e90bb614a407b83a30d120de42f885dc87d30c04203426786022d84180822505360a3418082cb0ac60a1458985b307d214a413383a71d310fa61808285051a16cc16582a905562c4c2e98585074a0f0c1f48e988bbb10742cb45cd952209522dccbe502522d9a228c4010a42114466d45b385960884154820487c732441af429985320f8c5b545a1973e16822d6cb9f04e115be73c83270aa70dbc174454d8bd6336a1e4c435079111965d984648a4f083c56f411f823e1ae2181c30306bd13fe6028b05025e2f32279c327130112561e9849489cb02ac0d544b9956e0a9c324449b816e295224cc22317fa0d5a237c35f0cda0d5a236c417098d11462918ebd0801108e2378c4687930aec1664397823a24d21bec7ed13ca064c42d4341895602dc1a0434d988e30742788c54869315bc7794325871e108a18cc397021a359a07cc45301f10bd62ba82d90942028409e841f07aa0674178c02d02a50b6619a88ca854b15d40504281889e04b41b4849284f70e346b3426f83b635a212ecda71131067e2168b9116aa19c42a9868d04be060c0cf41db86f6359a0b4c0ad198504b62278f3f1c35000e02b812d0afe19dc32c800308ea05a4403838f05e9065e7998d790c260e3421e8451098a13341788c0c82d30df426f412d800611f423d847500ae15ec4f086a10afe19dc303812d13fa1aac4ed412d88ea1af418480bb057a04b45d641238f3611dc3cc40f583262272079c10d020e149a072cbd3061502d604680b8816713fc18c400380060a9402b857d0d02188c05980e50a3e1f0c48f892d111e066c65b8517127902ce00180570afa1a04311867701661c2438287c3124e02d441c8b8d05b206441a6825d0bc2059c377849909360a0419240b5800624c4152893901e602d405d40f39e56015205ac92b089e02d449840b3923e000e02b857b0166000c07983091539000e07a80b302460b0423680550176000c4b740558d820152091c0f5016615ec63c81db04f503d605980570af611fc3708c828167015c05982a5079203961c7847f097209a410b8c4e816703d415280570afa1a043118123016621c44d1880711761db43b4819104de32dc0728a2681670a9407a812309ca015c05987d3191a384c1bd816903e207dc07e8d67132505a623f86a114ed02ce15280f5024605a405d84e500ae15f434086230cee178432c84f303e20d2418d80b30b6603f432c80571c2613841bd81cf032d02ce02b8651016513ce15280f50246139423f826f1c260df61bd82f59ae61fca137c47f0d42015c784412380ae15f4340862310b21fa43a18747131a16b42a280e513fa0bd44f040f58246015c2bd830901ea06b40f88bf68247015c0ef8dc5024609bc646837d035a07c45c2437d83be37140918057162d09be15281df04de153427280570afa1a0431186770bc213cc0f880b306fa03f41a4831b0b650df61ba82cf0e4216141be45b380ae07dc3e487fd19ce37b2059c0570f3e02cc41f44f383be0a9423f813f0222384c1bd8dad0ad235fc2d984f284df015c2be86770bc221643f48749131a2e3418d895b1bda18ec1538375028a31ac116867b01fa0aec137858b070a36b44f044e580ae0a942be86770cb2181c27245b383be2adc2d9458b8b160a5a2d9cdad09720a5c108858b845a37da272c05710f226ac51f877f13e6203c4bb8da9032202ec0fb858b01fa075c0f28b4d052e1392079c1e701e50b6616c892c8b5b229c3f4869f13f1162e02b89f3101e26ac0c880b312ed07f60fe8e590f1e265a2a6c05710e2201c4d189eb032225bc059c0b303ed066601281988a132d7c2c5418d86561a72079c0f316be0632283cb5f0bb9116e06e8d04888700b4374443388a23c721dfc45b0b990afe03e85088007015c6d38003113107f6422879d0336219a0b4c0570b0619dc303816903f90a96040857b04f70c242d941699b4e05a443841fd857e209a079cb5f0865020607981df01020dd43618ab700ae043c0fe83c88393170c1ea8d7b0d1102be2b9854c810303cc0ef80811b7a0c044e582930a42162c11281c91a3a36ea040c98101e6146c0798b370ae6015c152808100fa02bc0588da11b76172419d827b14aa149461585f6854b16cc07981df054a37142b9837d058a04442d684cb12c10df66b38960854b03cc0ef872107220e146e28585085e11741be42678a6a14a2079c0f3099e0e3c77b40f3854a0efc079830116260a747988e9104ce190c0eb8503054e17644eb8a4d04fa0d1e2c48dac84fb06ac06b80dd068e))) (q (ReplayFast.packedGroup 6 0xbdc04f801f01de0b1c0d681450256085a0a2c44f028a00bc1e98b0704e20bac2e8821f00e60ef418141459cb60f5473386f904320cf2095c01f02aa0bdc18285f502ae03bc2278ab7059235242498497028a04aa0abc1ad11422134490815f131504ae0d680fd110605942f386570256270c4dd8479197104ae16585f502ae03f40b285e70cae0d1c043826702550d1e45a8ecf197104ae07e8d8d025610a4039830389861792163c4a11d5d099e59284dd165d055e43a88bd072e0d1a09fc2f7018217d41648155060a072c04f80ef003e0ddc22785c303920da409f81ad12e6055c10bc3a50fad055e4aa81ad02ae2284426892102bf263c16380871d85055e42182cb1136021c5978b2909ba2c9209fcd7b0c3504ae0c8808716222a8c594813308be2cb2060c2f7013e03041ba81d7042e079408f8ab7060a055409f812b0fed04fe08f8ab71ace0e141bc412b860a055400f89b3011206b416588b1138204ac043886281f3123433181528183055418287cd05ee049c00f815505ee0c140e5813f12e6044404f80ef0182075c0f2821704260b0c3ad829701f20c0c37c8b6d0bf215742c78d4881f306b44a782cb12aa099c42140c18182359c6d08391070a10ba060c155060a007c4a7884312aa0b2c0d680f902ae22c40608087165e137459440f982aa0bdc182801f129e210c4aa82cb035a03bc1ec83b30eb6118c2c2856106d60e441d984630aca0a5c07c81cd02be08445848a9e87670eec133c8b1010e04ae5318aa302562c4209fc01f022204fc10b826708fe05a209fc47f027d0dce25f85c88397145c088c52306e6044408482c903962adc1c5c38f0b95072e0aa830506e6072c1c581c914350e963d887e30f461ad44004397872e27ba1b9c3730a450e0e0aa830514350de61ba83b3073d0dde0aa830512c9027e73f80d30b46027404f821f01560064102437383ce0e3c5c7437181322e74266436b98fe333c2cc435f8bbe186a1aec3911acd0d1e04381911621008e0118b5915aa04ac5bd43398aa60c4a166c19b05990c0e22784cb060639b42b643039b42132c6b38ca106d50b4646584a1054a0ce4668813c82ab055402282d115390c064998511125d0b4600f82f7000501565af8055021e0e142c2839f059d05960c88164859b064441242cb83360644435408181020b1c0cd886a84cf111423f8266858f1f5c040884c8533086439a4005853200140958a5c85530e1415d40ef80ee007c18280ee8547037c6868ef105450a7e144821e83b307643d14285876a149a13ec00312fd099e0d484cc81b303642a741c186e2070477e4077803e01dc64380ee80ef01dc4c082a71afe0b02100c0b7067d07b6039829f0a9d055600f8002820b07b44854081832606444ce40798a1a206a03bc10503ae079403c80891b4202c423f8077003e020403981a91e9d022614b83468103321c163847f0eb6022203cc10503ae007c0408201059a042403c81050102007c0eb8201059a0a140aa42018ad20b1c231408985760a5c1c2835e8103020408281df03ae007c04482a704020ef410a855d0dba1d5c13c8310840302245a6845f020a07940eb8ab7052e0aec153801f090602040ef82670786156c1118b0704021b720aac2bb070a35cc2c6800314450206040810503ae007c13e82cd0212055403ccab705760e146b9807882ab1cac15d838502a909f615382c70e561614232408181020b34084801f020a079c0ef81d701122adc15d85230dba02dc255807907a23522044c01f09060222040c2a704fa041415382c70101076640081950fad04161658105191e076413ec2850b09076664781559ae6259a085c5130d950416241801f191e0222077c00314b50226001898680f305546bb401f803e041400f83011626022436480791aba0cc427782d5021501e6180801f1626022403c827d03b207941cf8435059a03bc075854283b309f400f8301162602240ec82d11396158c2b382a90bb61cf419885b284fb2c4c044802f04f906ee28688c081ef129424a408996260c0407b81d703ca0f2418085070602007c0448563059a15cc07b81df03ae079c589835d0376148c24c828d053602e41e6830281130c0407b81d703ca2c4c1e483010a0e0222057c1e70a450226180801f162603dc1ae85db066202241c280af059a10cc6b3856706ee0dcc1f184a70b2e06ec29e4373853614a41d1837286ef0e941b9c3c307ae0de2057c02d003e0c0458985db066207940f381df03ae0b1c0578de903760c0c291435d80e608541f184ef06ad0d0676e8c9904450c0e1c1845083db0dcc0f642859b42259a00fc01f07d2075c589827d8b1202246d6401f8602007c5a689808103359c4b3401f821e260400f832701ee077c0eb83010ade081c281401f821e0c0400f8d51053a03dc58982c703ca075c14b81ab09ca09f4039854e803f03dc0ef8377058203dc58981d706ee007c0408285058e079418089670c8211bc68b835d06060d042bc8de9091911be74d848e81030c046dc808114b511461e0854d08010dde1428b1301ee0b1c0eb81df0602022408485d3070a14241bb8d811ae615e42d0846e86ef120c52d8509090615e423a8109162603dc0eb83010ba60e1404482c703ce077c0f285c509960ddc02b848d092e13f422884e08b8b16844b345098212) (q (ReplayFast.packedGroup 6 0x72e00f809f01a60b0c2be86770c0e0bac07681db12de001c0e542eb901221cc6d489048587027c00f857d058635a4076837b15fe196c0e542c38afa19dc30382c30176072c003897c85870b0c0edc1db01d90b0e40e891b1b5222220dbc1b71851069e14d828d0dea02e204fc0570a36027c161852d0a5614bc14e82eb05da11d46af816b034e0d44190824317821b5a176c2c3053a027c297852d05d611fc5a78351189d0bae56585e306b5027e28d829d013e3a5c1758acb05d90bc63dc87a90fca3a4c3f342eb8a620cac2ca8721031a13ac22542cf858e1b5208ac4d7022903de22a80f682c7058c65d42cb884a0f7a164c41d0d750aee08383be856714c41f04115856604520fcc6b31cf107363108eb2813f034c15d81f9003e027c16481cd0aa10b26414888d116e12743d941cd839a35820fcc2bb08ea07e414e809f02ca33dc12088c48577034c2be86770c0e007c164809f057607360e68a6c85771ecc4148da9111907e650e82c305760a74785855d08762cac0fc41cd97e60732164c80d10ee36a448442c7889e182215dc29d05760b0c39942c585e2399a161c29d1d2d0aee14e839b06b5061e244814f1ab2061c18a40d581aa35c4127801702b10ae673a8596855713ec24342a99b4619e405c40419dc60102027c151009d073641b808711d1071e2d48ab11bd1034e2d2806f8a3e0e3c0e6806f05821c8406984e881f711b4266406f81f601bc00f80570a2e160c15581c705720e3c0e441c785560aa402b85170b0601bc0e3801f05760ae615c89be85770cd4156857509960fd41b782f285730ae41c78430857319fc329885f1432281426489928557145c15481c705ea25842ba82ad066a0bcc15c800c85530aa423a838f1ae62872154c38f003e02ec6d980fd054f359c50e406f8b4a01ba14cc47f0e2d03ce2278d671a2e11ba069c56501e6119a037c51f038e0a640e382fb1d2209c4146821701a6071c17d8d5d00dd034e0e38299038e015c17d82710a3e034c109847085330c9c367427185f60d5a134ce79149a099e23181af1c91094e00b810d0d35026e0ac809b03e1093e0d28dc8842f15d432f41c98392359a109c2ad064e361c64c833883e30694186869483db0cbc2ba85da838f147c0f881ed038e0b044b041f1838e0c6422181ed05821c841c541ed838e000c6d1832483cf007c05d41e595fe03f46b688aa83932bc40e441c78a3e071a0edc8851ebe20620e3c517038e03ee23a80fa838f071c52c81cd038e275400f80570b06221433b8a1d0c4a181c48b88c514720af421680fd03b62c3a0efc4970cc1071e0e3844f00060e3c27486931ace159c2af84d31af612dc1198914838f217c00f81c70175075e05d88531b521f820e6c38f08fe09a20e5c85f038f36cc0dfc1010fe5065e43288f9140e12743fc416588321094262415f91ca3d7c3ee415789f20f0a0a2c1450ad5055663f8235199e126c3454145839a0a5a09fc419082e1672095c4f70ec500865e08020824710041e780b8823f06fc68740498092093a088cb911b6e19c2087c3311a890306091847d018104260888e2e81df1f144a8883b0d8e258a060c47b10ad02964548087137501de0c583511e3e12d2025c6f10f5a11ec452404193c211ec3fe401f803e010415380a50095018e0748f42809703bc77f80ef009604ac00f857300820a9c55b801f168a04241c9404b803e03bc2b98041169a047c095804106ea07940eb8ab7003e12e426a83788083007c1a4804a803f010417c801e8083007c1828dfb01dd007e0aa804b003e296c17b8b371c4d007e02085210096007c03b815500820fe4522401f803e0554087804b00820e3406085f5035a205c4fd893f03e2018a087c0550081030655b83750866119c229839e80ef1474020405588fe065a020c04100aa043c060805582aa010402a82a71afe323c0f380770bb20b04522852316a2094a088c3fd06cd02be385853c80ef0104057807702aa3a0a057c04100aa2d341538d7f191e079471381d7156e0f2408880af055235cc09f833703da0d3c26186bf017104fe64781d7054e35fc31d8757077a0d02057c04100aa0a9c6bf80af191d044602a82a70082323c0eb8d7f0b5a2d32087c2ff00ed0156020805500ee0bfc02540fb871e09a2060c0411bf5022620f859680ab3bfc02540418182043c020404b82aa25fa020c0c10082077c04440418182010400f82f7009619cc08882c301f60152088c0c101130b3c15580548097010406082f701de007c044837500960b3a044c0c100820bdc07784a11916079c1098523060e3a5a025c4a117c215a42b1835e8083030402082c106ed010606082f701de322c02082a706ea075c109804b088a1d5c2ae8311060e37c4261404b808202bc1ba40418182322c02081d703ca0222020c0c105ee03bc00f82cf0ac60aac0ac869b1c8a05dc025804100360dcc20a40c1818204441c1813f1b420b140ef82f701de055c14c8311066e057c15d8b070df6087c18f83d30289057e017815f1cb6399c19e415f889e35240a28593038d055e22781df01de31ac115822d0df602e420382ba828b35242528288827f0554182897e8257055450d41118182077c16781111ace36842c24111860a03040ef837502aa2592060c383027e2adc06082c50592055418281cb0222) (ReplayFast.packedGroup 6 0x38631e835880970134103829b0526189c17d804b06a60b8c0af816d034d012e026820705f6012c070896682bf05dc0be8f3b036a119a070c111029a0382025c04d040e012c313815f02db09ec027898682bf0bec0b681a680970a3431382fb1922192c5b98a5b15e6012a026c2fb009a088a08fc56102bd0136138832705c60b9417081fb0c4e0bec08f81c7009a043408380c90062070422f8de9078613f46a481c994b601141e2404d85f6071c13882e503f62bc4112804d03a617ba0e3c271023e0c9c171862705f62d6c163881e823f09c4193811f1a2e061e0888966823f09c417282e103f60c9c17d811f030e014c14b80010ad60e1426c418783f60bec1128161030d047e64881ab1dfa03741128367078611641c2811e837f0ba411081bb845204920b6c2e702d9069e5ad87f8815f02bc6e3419f8bde09520ccc57716d2080c2678736832f0ab41248312832707bc0288ea4830f07bc2fd825280c715dc03141838376231a0b6c00d19420492091c4630776119a079c29305360d4c0798f3b02b203ac1cc8ee681e70a4c14d83531b91023e24f83cf027901661c6844f14ea023c0fd82e9065a0f0423780f302e20164091416b821a0d720afc5650ad21cda047cd67089e3934083803107a23524249808f09fa1002096c9190a1a243a08cc33303310446227846e81270e5404940e19ada359c1c88385077620cc018404d809a07ba031c0631d150246116802680a702440f080710722043402940d580560abc0fd8f4281931b641c4409b8c262124799405b800600be00f8057005e1484060802f03ea016a044c5bf011101660398058811f0ffc75b4077894a14d46e9405b84ba02ea02cc08f05361104070402f80b200bc06084750082016c14981a51b4629c467080611c02103202dc1a514e232ac03084a3034e380406a81f0805f0164060809b052600bc4a98e0104a2062c49187e1137207dc4df80fd1ac900be04d82930176016401785830cfe194c33e85af0182016c064832b1c0209440c5811900ee04443fe89e103ee03f46b28a0480ef160c33f865300b6030419582931c021cbc7298a3500ee061c50c4119927a044449640c98182160c33b867d0b5e19d4308805b17e619fc32986250686056c48e863312fa25a433887bf17222d54697811880b70a4c0608da319c211fc198870c80b304b417789d5005e04b42c1867f0ca619d4308867d0b5e19dc312809b04760d0c52c8a390ce22d543df8d2f172210440c1825f01920a0c66585fd00b2016c387861506460b5a08cc19f08220464179412d818206946d1809b0526338423f8e5d195610e416a8275095a110c6b98385077217bc10f409b805e136c29140998136093a017c16b0182136c14e815f03e6146c37c802f031a3c2c2ca8591038e352416180ba805f1be428d81f30e420d6c1598db5031616742ae844f092e10a45b6809902da04340968281005e118411b81ef08ea0904135889682d703040af81f31301057e06081a5169d030602b801f0181042e21e838d1c5e11fc6d68b0b099a06e4662840081df074444a40ed809a199408940cf8e4e013e00f80cf01a6013c31780ba809f034c067804f008a03b40778aff0202203417a87f081df242447982d911a903b643b885d05b220f2067c01f009e0114060ce0b06f602ec57f80fd1ace06fc42f409f808a3a72027c0030097034c025809f032e013c060801f0d5e0be46d7860f05d603b42c086db0cfe125c3298671138d030658e832b12dd013e069809f032e012c357801f01820be40278901019e3d7c530404f81da0cac2c0867d0b5e36bc30782eb02be03bc02782f681df21447af87de81db23543e38f5f1079030600f829d00ae15f44b786770656181c1ad80bb0606062c57384971226282a027cd2d0f7d012e0cb804f009603b423a809f01820a4c087857306561b6c72a859906b60bf40d580d70df614041e340c1813e0a44076404b813e065c076804f0dc6042c076809f01de11d40b581c908fa11dc02580c103961f6a027c09f003e065c07681930526146c148847506560d6c2728c910cbe14f42b18db5009e27420c9c05701da034c0c9847d08ee007c1784193832603b404f81c988ea369c0f2419381da027c077c01f0f7503b602b801f0b0619dc30381d701da065c0c981db03ce0a4c00f86590c0e137c2be837b0cfe194c0ef81c901dd077e195835b0d2e062c17b40ed813e03b46d987fd020221a20edc51b032503b60c9809f003e146c076419380ae079c2e381d115fe16040ed80fd04dd03b607688fe82bf15f433e867f0b5e194c0c987b7105a057c46881df1971064e18281930f821ed45c88671065636da0c9ccb90326125c5aa88d90cc223da182c835105e20ac0ef86708603011418043038ff636a44334197813e034c0cb8a2d10ee1414069801f12123d7c40642f98ff6219c7af88fa832f027c177819683870a4c112821d06ae347412a8c6b064e070a179c25f19a5065e02b809f05e6007c2c18db31ad203f41bd8d67032d0bde5358b5485e7007c48b42ed803e2422167c29d1d2e3abc57c8356813f027c17d82c7808a2a72161cda71129027e02b809e83b7208c7af87aa839707440438b30813f072c23a801f013e0b3c076857f0cee181c3f98da910bd027e0e58475003e027c50c82c712f9)))) (q (q (ReplayFast.packedGroup 6 0x34646ed4007800e11fc051400780423b6400785550942001c0108ed9005a02ba003c0211db23694003857502620b52003c00f00423b646d2800704ee0b52003c00f00423b646d28557003e001c18480211db21124030400f80423b6401680071b4a12846e382a50142167400f8561091a003c184808f002609d406c855880a3029442d402d8942104c20c81848043008415285751b4a00b40dd8132807302f42e08682805b00842508e6105a2146417a40219b4a128401084850561008600380210006128400f8a4f005a014405080390ac2123403d800f067609d4184821b151d0146016801f000e00846d2853104f2130c18e80d7054100e600f8007000612840508561091a186c03d800f1b22363c090833b016e0c2403b851b01da08fc454402d803e00846d284a10b3616742b085310a66123430d81a300f6054c01685a88043008401c84a10b361584003861b0e7206a40a7827c8073128406e8e2e804300842508051015602b406b80af007101460038da5094201441218279083e022419d405180a209d405085610942371c00f8007091a003c184808f800604945274051894202842b0861b000e369402880b88043001c6d280db0042048418e808f014200ec0d4408f800e128420f8089848a06a2010c0db0942166c2ce856104da123420f802080ef05bc0724051816e0f940a7853a8073007c00382a080433694250815d048633ec30d40079b4a128400380f9004200e40d284eb027a166c2b0861b02a600b408583d4807300e476c8021000e12840288ddf02fa0672028c0391db2008425080071b4a142c2b0861b087a05f201cced9094200e4670859b0b3a09b406f815e80733b640108447031900ce01980391681008607c84a11b9a001c05b80ad00423b642098437027e106404c813c804301dc05680b701f212846e68007034a023c09e809d0826107c20d86850112131411a82b90b3a15840288d9106a20d4c0158bfd0a9e0eec01040f9800e06fc0de81c101f211fc30b4021804204940e1c057149d03e60de852101f106f62508da51c5606f419882d481f3128400381bf01f2070622b8152837f128430d849105721154290862c837b338409f828a8377129420f8d48836f007c3b98017134d06d62418a1a8333058410f405980b222420cbc1970906205a0cbc199102a015c0da8519032e013a0dac47f03e61f220ccc47f0ffa079c23a81991b6603f43f081a784f61fca0ccc0570afa19fc329867d0b5e2e443388525092e20640cc8343000638c43e441998cfe194c33884970a8a1fcc3e986610f91065e0e7801f199202ea0c8c1cf0211061e2428d8082fb0b14689416d803e0c220b2c22f1d51016602c89348133102404c815f8ac20aa20accc6b04ee081401581c50622054a079c51d01e5052e02380eb02e2044a070c90101c104ce0d181318942028413c859a825f2e24571812f17b504b632a86ea824b2a3c10d834c8247100429085a280f301e44cf880a80f3143c03c41118c5216f4375410d808a369a084c057199103ce0f180d281e3181415e40ed98a6108c5d740e9882e02e2070c12d120d006600c86a2818f008c55d823d157d03162bd8045005e0c2205fc2ad1e92007c00b409b83222e0204bc3350b31024e0e7804518f501be098813315c101660e8805880d707442714059803e2332028c4bf02a6123a026c10d0125012620c8540802f0bec004804d023e0bec02c856f09b60d0c169838f0332147c28b853900d601440228017183630f462a8c290cce17b42e7862b0b5617fc2da8049042a30c41438461077a3122024c22315ea00e43758381167a0f74024406b837a07aa02cc575065e031a026c00904060134105851d00de0142026c009009a0bec1f5820303f6136c1a1838f06820144022801715ea30a461e8207007230c4062806b0b6e16ec2d5860107020dfc12c83dd06c20afc59e40518c4e0bec0f68a5a809b002417d83eb071e359c1098960802f1474037400985f6005c0f684af0c4e11fc2f4804d00a2047c0d7811301d20ba4196829905aa03c41a98e2f02ca108402c8a5b008a306c6188c490436002202ccc33183a315462382df1895014617d801708fe17a402681ed0c4e0d0c0ff8203059e0144038820f0416026c134837103860b5431c80bf020a30c40db8c0e80a3005c10181ff05aa11fc084404d968e2c2c2b0845307220354147401785f607b400b807105f601447898203081e018c0264051802e0bec026805105260a74107856f023e33b41748097020e016428a8353051a0a7425480f302b2184c1e08179076a14e41fb8426812f35ec0c3405189e609c2026c071009607ec08f812280970a5c00083bb08c5005e17d81ed05f6012c2bb820316ba0354149829d051a08840f780171e862b7c47383a70a7d012e17d804b0ade013414e8293023e014404b8ced01c203b402cc0590a4503b61a9862705f60722070c0ed0441025e17d865c80a30a6c14982fb00a2057c1a981be80a30a4c17d805106a608840dd81a70222054c015819280a30a4c17d82e9024a119c01580510441012e025804d03f6025c193814b05f603820a5c10d0192117c0838031051a0a6c17d851519da0e8c7a882bb0ab20f0a04bc62705f60b1c4c3404b809a07ec17d804b1cf20c9c0cb856101c2052c2338399012d) (q (ReplayFast.packedGroup 6 0x19c044867f0b62065c15380fd0286021431f8980804331846108c5d18ce01a46084003803e02ec02b80210006004c0178a4681470e6405140978926000204ac4f1038501ee02b890280ef143404b40738316050a010c0211991018604a80ba80a3001c000403b808a014401d88d280a33324469403b81de257a016c0130005006e3588816800b001465f80070026286a002c013000a00ec1958ec900c21662002c32b003e18f40d5871d09ca001458e801b0b3219a403d80bf1daa145c0ac819880370cac58e8e55002600b400f81b50dbe163c489400583560374068832b09ca1c74648863d197e004c72a801f0172122433082c90926054400285630abe15cc2ba891518d6006c125829e8037148c699838f09d100161b7801f102e166432f8073003602ec0288523193a01dc735835503d202a40024073855a0aaa00dc01f00e60a3c00d8391033e0c3c0ab40b98656031434c40af891a000201dc03b036a0682055c9ff1152030c4f74077924a270c358885480a3216c0288076802700040098da1027200bc055896e8027001c1958013058202bc71b859d04e634cc02785190cc102be0098ed5000e0b04055832b16a6007c252848b0a2a0d6c194830b05fa023c291804f0dbe163c0b0408f871a1002009c0570656004c2cc856300760c44290824b009d004e149801300f7001c28d86610b1e023a009c0ab06562d4c09c802f000e0a4c36d8013092e01ea055c4d10156139c6b940ab81560e3c6b340ab80ae03f423a81cf003e02aa056c2030de5027e16e8486812b0114664407580ea038a036c07500d9021604a809103f900d6318803480ef205c080815b06fa29fa029c2010955000650e8001015e01dc0298517010a00bc50540858da20bec042407780a601dc0178a0d0a3a034c0e7801f021223da03bc75d0271014e4b08053013e007c05c8519141a02b403b40b98a3a027e029809f01a6000c19a80b91bdd027e0018a0b003e027c47a407791ee22bc6d38a0c80a7146c50c400180ee03040798a1d00ee030450581e712c2016c2898521018e2bfc70580fd06f6365411683351caa014c00040c78a26033a062c563122a19ac2b9832b0a7a36d2060c0af143901de50e8077015f306450d4077943a02bc4b081e7115a0fcc03b85250182264413f8003008a30aa060c4d1000602e669a8d9480ef01dc00140af943a079c60c80af1436064426840af943a02bc50787530272015c05c87f1125228742bf86750c2219144ec847b023a051c65740b9943a15842ba85731412144457f80fd168e24a44ec8a030fe204742338b6d024e0e345e4842d137902be057802f143502be17d85750c3e259428982c2815b011402d40ab994a02ea052ce410471028e23f80c88143041c03c409d862a0cdc05c4075803e01d204cc0451c15024600f80bb012204340174091800601146d381e6810b146c14e86cd03d902060b681ad17ee01bc06081fc80f7289c403816710e101e60188387062d01be04081d8804713fc037802280bb0244160404b9a32099a020ca6f0276297a01ccb7f02762b12011cacd02762e12008c01f123500360068041000e206423d89fc801b276c23d87f2801703f403c801f01c2040402b80990016003450f8e0d13050036527850d141e38344b9400b81fa01e400f80e10202015c04c8a4f001614340258a4f0a1a283c6b3807b12e5002e03c80fd003e038408081030016015c006809913fe04744a18105143e18844c1400d8132004416981270072008c0068a1f00f6260a01cca4f05a601e428689ef00ba28ac01c8479149e14341bd838d138a2d54216864d0c4a0f9c4b983cb18d2283a02ec127004706940b68a728023004449a80231456012e5a3844f141d008e01180399ace283a011c9ef00f211e4524837b071a27145aa842d0c9a193c32b86250bae188c1f68141036e021465b80388023293c2868a56801b359c50f400b80f2007c070810301fe040407e8137025204d40068045024e002c5d48d6d013a008a005c18b008a049c00f80790016359c008850f0a222832008cd67008a049c03c875b0efa008c5ad8ba300e20ed41de804b174a2e9c0d9805d06c610140084023803e0314504400b83160eb41db83bb158a2b1c5ad84050196031418085810cea318c308818105b613c4131800a801b062c0068a4f0132028404e81270316293c03c81b5089e359c5b683ad07762b1c3898ac516b6032c20284ed09e205b45678abd06860834635860300462afc55d854b0b4e063c51d409d88c611a46f1809c8143293c0c5800d00f202840518469013b2b245d482110139028e0528a4f0eb6028c0bb8053036a359c0a683ad070a00c456281fb07e1028e52780a316b60bec3ad83ad076e0e141c68391158a2b1c27888a3157a07ec0ff8209041a12f411880c6814b0eec051cd67036902860c5836f02ed026643e8874801b1d6c5a38b0b072211fc2b08565052e026402281fb149e003404ecac9172e0ebc2788bba813311fc35083a1159101e603c8811100a025e2898a4e812b02543cb87a7032a1eb204ac2cd01ea2082047c32b069638042cc80ab00c206aa044c0450afd01ae6e7806a80f7113c6348d590d1e025416040778aea025a039c1d5022901860d282ca805b01cc0b44021839e1342009ce530a6d003e19a82ad193a) (ReplayFast.packedGroup 6 0xb4c6c0833f145a1d6c4ba8ef9101a066c003887700ba11aa003c09b0a8e2a2a001c3ab06f60ee41db8391071e0e1400180070016003c00f80511211003e028850d003e2442005c44500a20042003c445087200140048007005203f40288a4101e20b4c01485f500a2061c4f8800b1019001e01480fd05a617d402881870eb6001c28689f300260af43028611102632bc08e800f006621fc02085d4802714340288187135d003e013846a800f00a407e82d30bea061c00389ad131a1f54078800b823a18445ee803309e200e45dd4007805203f416985f500a2061c5008a53002a232407e82bd0c0a18443ad80330512207401a811d195e2f741a28e04800711141c783b707220e1401b8dd1000601dc00f80e10012271422384390eb600ec1fd800f002600c4354800b01d6001c01683331d4601ec1138087048d004e6e8800300ee003c00f875b005607ec005811308c6298c0438013000e07542c5403b9ba21d6c235800300ee1d6c222800702ca0b5201bc44500a200dc49b80510a1a251201bc0511275009e028831b12f6009c11685228067130406e805f003100060a88000805f053c000402d8d0e0462012c4a50001006e60c80048007000c52240138006060a007c003110d001e0018982800b000c52d80510006001c4d9801f017600144418a37002625fc0fc800e8027000c00f80bb000a220c51b800713661bb4007c9fb003624fa003c007005a0ab419a8313015a004c016800f000e0cd415683110456085a009c003001e00144418051146e06541a1801f0176286c00980fd02020092007c005000e00b419a85751bde397c28d800e805b000c00f80bb127e00144418051146e006c4fd4025832e35b2003c00312fd0016001897f0002000c00382c10a36295c0018007058228dc0a7801f01761e3431f89d3088610b4012818b000a05ec07e82bd0c1a194c5348e1a800b000c3c68007058218fc2218025029e00140b98ee0804b053c5d0817900f2023412680f701390016002825102f1000e0048003005a013a006c48f0001000e0ee800100060034012862112dd00960ee8024805b007c0e7806100050096523800d801a00862278000801b016c0048021009e003400f802508ce03f46d68001039a12ea012c37b01310086049805a8033386c00040179ada000200ac1d100d500260048cad000100260008009071a36846bc8d6708fe00542268017005a00940178019070e011c29080330a3235e423f8da11daa04ac08783c1011d006600b801f071a359c00a8025005e00646bc81970ae60024016844d0a3a11fc093844f1b4200dc01884b30086148401d802102da01bc0d689351e3227ba010c02d007605b403781ad17de0084097403b922a043c1194037802a005c012802f001200b46bc847f071a359c07589d1006705b403786e4805f113c1c68d671b4205ac083840b052900960048017005a25fa00bc009002d008626e8080802b002400a80178a3a296c02d8a46802b14742908009005a14645278d79032e007c1c68d6701fa11d4010802f023a005407082bd0c0a184432282db012a11ca00acd79032e002400f802d149e005c28c8021071a359c07e802f023a049c1ee80250796023c1de83b1163e2efc5db8acd00660052017c059128624d435688cc804b002400f8d79032e00b452780170a3211fc010838d024e3684012808f1a922f145a18c5b08820ef41d880e9023600f45808c5f04ae02f41ce806c804b00b44bf82c1010204ac76a4021815623c200bc44f003e0e346b3814b07ee124a00ac11102fd004e05d8a57118632544d9400985fe14840048a5b12fe15d419a8e27055a027a004c38d0012359c0004009802e024428e8a0b01fa002400982031e2615dc044867f0b62003402b85210216147400f82d31b4235e42278161002a065c3238021043e009476e8c09010a3afc0a18be917ca04b459740178a42042c009851d071a005a012c04d056e0d92010c0890cfe16c4006838d00ce01cc01040158026080c2bb800d00ae148428e801f071a313c06a811f0326119c110821d050a018a004c0130406147400f838d05f6002408f8015004a119c0178112802f003400f86d31176005c459820301121a04311867f0b62015c44f8c7b039e00046b387af01fa066c76b84f50285004e290810b001a004c01f803a8027015c290810b0a32147400f8091006e004c523403f8026231201dc89f1166226446282c10312209a01bc0911346024404486810c4619f42d7800d05a602ec51f8a4313d6289c13f826118da32dc76f8ed7019612c421581811b6601d45da402f871a36b417f807f014e02c46d0851d005e1484253863f0362007c6e6803b14b500be03e817880430f7417d800d008a00bc02a8575015211a46b38467034e10cc1de83b50aca15a40388219042202e4091808303720f6c14b8145016e100c0d9836d017e107c2ba8045004238c42cf868b014a0c6c11d8069007e302c609854904b600da01fc03f011502fe2dc8b9a81170114169808b186a31945e88bd9019a096c073408b808a0b4c1328c570be618740458df5129501a65b78b6716e22d940348b7481731484160817502aa0512054c2fb0422003407e80550aea019c044867f0b621d7c4b487c90286066c4a5402f805e35e4000402f8a42042c28e82fb001a))) (q (ReplayFast.packedGroup 4 0xd40048e95001d0046010802b006a00c4016801508c606bc005801f1c920062005c00d0042006c00982c1005e3b1c0bc8011004a002a006c02100560034230401b8036260200bc0290999003600b8385006600341d483ab0cde38bc01c400d870a117401d80d7007a0024006403b9bca037401d803d0031005600a8052807f0054151403d802a017a002c163000900ee00a845a803b005400e4039802a36aa01bce81000900d66eb8004806733fc00240318b0e0012016c571000900ae2418004805312040024001816e00ac00082b50165009e0148004802b398c002400d812e3bbc0064013805e0032008c117167d002e03e80b48007000c00283b719f9000e0018004800f075410f825503f631aa001c007087e10ec728801b000610a41bd801f001607cc5b680fd00220af446d40118c1618dc4ab83e70796003e25580ae8017001c00f8391087e39445b6811301d6025c1648018800f000c0058007076e375c1698127147a280440e847900c9002e00382ff00160edc6eb894480170bfc28b801b126e0dec72883b70036146c23180fd00160054449400b803e233a003c0070906002c2868dd11bae24ea005c4831bae001c1c78dd1126d001e00183b707220e3c1c28dd7000e143452840079bae360417689a90012375c2a281490092) (q (ReplayFast.packedGroup 2 0x240d78027001a005c00d807d06e205c40508d70800700040068b4f0012001401b802d004e17d401480170042118400183b90046014435b800b0146001c291400b801a000400b80090052008423083b907de131c00f804b012d00060058021003600ac0d784630022003c00f80010225003e015802108c2) (ReplayFast.packedGroup 1 0x33000200140018001001a2d3c01b8563005203ec00b805100360074144803e800b00a40108461070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21981 : (runProg 6 (evenMask 217) (s21981,get4 s21981 0) p21981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h79 h84 h94 h100 h106 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s21981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4887 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R (R Z5815 u63 63) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1972 u110 110),Z7475,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3550⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5051 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R u61 Z6299 61),Z1202,Z1202⟩,(R u106 Z2280 106),Z3864⟩,⟨⟨Z452,Z5403,Z452,Z452⟩,⟨(R u84 Z1431 84),(R Z6872 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2658,Z4346⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1738 u36 36) u42 42),Z7198,(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z4698⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4924,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5836 u45 45) u63 63),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2021 71),(R Z7625 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3616⟩,⟨⟨(R u7 Z306 7),Z5245,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1228,Z6715,Z1228,Z1228⟩,Z2430,(R Z3998 u76 76)⟩,⟨⟨Z519,Z5441,Z519,Z519⟩,⟨(R (R Z1576 u29 29) u63 63),Z6918,(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,(R u126 (R u118 Z2818 118) 126),(R (R (R Z4408 u29 29) u53 53) u117 117)⟩,⟨⟨Z798,Z5638,Z798,Z798⟩,⟨(R Z1788 u36 36),(R Z7248 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3317,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4976 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R Z5856 u63 63),Z1082,Z1082⟩,⟨(R u100 Z2069 100),(R Z7750 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3694⟩,⟨⟨(R u7 Z338 7),Z5305,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6753,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2489,Z4102⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5505 u53 53) u63 63) u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1605 u79 79),(R Z7014 u116 116),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2876,(R Z4602 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5730 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1866 100),Z7277,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3375,(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5033 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R u61 Z5971 61),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7825 u116 116),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3783⟩,⟨⟨Z386,(R (R Z5348 u53 53) u117 117),Z386,Z386⟩,⟨Z1378,(R Z6791 u116 116),Z1378,Z1378⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),(R Z4282 u45 45)⟩,⟨⟨Z657,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z657,Z657⟩,⟨Z1659,Z7079,Z1659,Z1659⟩,(R u121 Z2956 121),(R (R Z4658 u53 53) u117 117)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5798 u53 53) u107 107) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1928,Z7419,Z1928,Z1928⟩,Z3452,(R (R (R Z4855 u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4891 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5823 u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),(R Z7510 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3566⟩,⟨⟨Z268,(R Z5055 u63 63),Z268,Z268⟩,⟨(R u84 Z1209 84),(R (R u61 Z6343 61) u116 116),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2334,Z3881⟩,⟨⟨(R u106 Z476 106),(R Z5407 u63 63),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1443 u76 76),Z6893,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R Z2663 u116 116),(R (R Z4355 u53 53) u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R Z5604 u53 53) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1743 106),(R Z7205 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4711 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4936 u63 63),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5840,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2030,(R (R Z7650 u28 28) u116 116),Z2030,Z2030⟩,Z3641⟩,⟨⟨(R u71 Z319 71),(R Z5283 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z6726,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2450 u79 79) u107 107),(R Z4030 u76 76)⟩,⟨⟨Z547,(R Z5482 u45 45),Z547,Z547⟩,⟨Z1581,Z6938,Z1581,Z1581⟩,(R Z2850 u63 63),(R (R Z4418 u29 29) u63 63)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5642 u63 63),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1817 u107 107),(R Z7253 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3326,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4987 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,Z5860,Z1105,Z1105⟩,⟨(R u100 Z2075 100),(R (R Z7761 u28 28) u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3755⟩,⟨⟨(R u7 Z342 7),(R Z5311 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1328,Z6760,Z1328,Z1328⟩,(R (R Z2504 u110 110) u128 128),(R Z4118 u63 63)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5516 u29 29),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7042,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2888,(R (R (R Z4608 u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z854 65),Z5740,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z7285 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z3386,(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5038 u53 53) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),(R u61 (R Z6063 u28 28) 61),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7851 u116 116),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3824⟩,⟨⟨(R u65 Z415 65),(R Z5372 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,Z6835,Z1388,Z1388⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4298 u53 53) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5568 u29 29) u53 53) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z7133 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2963 121),(R (R Z4677 u53 53) u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5802 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7432 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3469,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4895 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R (R Z5827 u45 45) u63 63),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),(R Z7559 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3572⟩,⟨⟨Z290,Z5220,Z290,Z290⟩,⟨Z1217,(R u61 (R Z6455 u28 28) 61),Z1217,Z1217⟩,(R (R Z2345 u110 110) u125 125),(R Z3919 u29 29)⟩,⟨⟨(R u106 Z486 106),(R Z5411 u63 63),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6902,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2671,(R Z4366 u63 63)⟩,⟨⟨Z770,(R Z5626 u45 45),Z770,Z770⟩,⟨(R u106 (R u100 Z1753 100) 106),(R Z7213 u116 116),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,Z3255,Z4722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4947,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z5844,Z1070,Z1070⟩,⟨(R Z2053 u36 36),(R (R Z7695 u28 28) u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3649⟩,⟨⟨(R u71 Z326 71),(R Z5290 u45 45),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z6737,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2463,(R Z4038 u76 76)⟩,⟨⟨Z553,(R (R Z5495 u53 53) u117 117),Z553,Z553⟩,⟨Z1588,(R Z6957 u116 116),Z1588,Z1588⟩,Z2859,(R (R Z4454 u53 53) u117 117)⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5647 u53 53) u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u100 Z1849 100),(R Z7263 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3337,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u118 Z1118 118),(R (R (R Z5865 u53 53) u63 63) u117 117),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7766 u28 28) u116 116),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3761⟩,⟨⟨(R u71 Z362 71),(R Z5329 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6764,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u121 Z2541 121),(R (R Z4239 u53 53) u117 117)⟩,⟨⟨Z644,(R (R Z5534 u29 29) u45 45),Z644,Z644⟩,⟨Z1638,Z7054,Z1638,Z1638⟩,(R (R Z2902 u54 54) u64 64),(R Z4626 u45 45)⟩,⟨⟨Z882,Z5745,Z882,Z882⟩,⟨Z1902,(R Z7292 u116 116),Z1902,Z1902⟩,Z3427,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z5043 u53 53) u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u71 Z1169 71),(R u61 Z6183 61),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2212 u41 41) u59 59),Z3831⟩,⟨⟨(R u65 Z424 65),(R Z5388 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z6844 u28 28),Z1392,Z1392⟩,Z2623,Z4303⟩,⟨⟨Z683,(R Z5574 u29 29),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z7156 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3048 121),Z4686⟩,⟨⟨Z935,(R (R Z5806 u63 63) u107 107),Z935,Z935⟩,⟨(R u118 Z1953 118),(R Z7446 u28 28),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3505,(R (R Z4877 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5832 u45 45) u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2013 71),(R Z7594 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3610⟩,⟨⟨Z295,(R (R (R Z5231 u29 29) u53 53) u117 117),Z295,Z295⟩,⟨Z1222,(R u61 (R Z6555 u28 28) 61),Z1222,Z1222⟩,Z2406,(R Z3982 u76 76)⟩,⟨⟨Z499,Z5415,Z499,Z499⟩,⟨(R Z1499 u125 125),Z6910,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u118 Z2812 118) 126),(R Z4398 u29 29)⟩,⟨⟨Z776,(R (R Z5634 u53 53) u117 117),Z776,Z776⟩,⟨Z1765,Z7224,Z1765,Z1765⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4962 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5849 u53 53) u63 63) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u100 Z2061 100),(R Z7737 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3677⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5298,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1288,Z6749,Z1288,Z1288⟩,(R Z2479 u64 64),Z4058⟩,⟨⟨Z561,(R (R Z5499 u53 53) u117 117),Z561,Z561⟩,⟨Z1597,(R Z6996 u28 28),Z1597,Z1597⟩,(R Z2872 u117 117),(R (R Z4539 u53 53) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5721 u53 53) u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1857 100),Z7273,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3353,(R (R Z4790 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5025 u53 53) u107 107) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5870 u53 53) u63 63) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2164 106),Z7791,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3776⟩,⟨⟨(R u71 Z367 71),(R Z5337 u29 29),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6786,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R Z2556 u117 117),Z4254⟩,⟨⟨(R Z651 u79 79),(R (R Z5553 u29 29) u107 107),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7071,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2914,(R (R (R Z4635 u45 45) u53 53) u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R Z5790 u45 45) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1922 u117 117),(R Z7397 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3437,(R (R Z4837 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5047 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),(R (R u61 Z6227 61) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2249,Z3860⟩,⟨⟨(R u65 Z431 65),(R (R Z5396 u45 45) u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1424,Z6858,Z1424,Z1424⟩,Z2651,Z4318⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5578 u29 29),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1706,Z7189,Z1706,Z1706⟩,(R Z3069 u107 107),(R Z4691 u63 63)⟩,⟨⟨Z943,(R (R (R Z5811 u53 53) u107 107) u117 117),Z943,Z943⟩,⟨(R u118 Z1962 118),Z7461,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3533,(R (R (R Z4882 u45 45) u63 63) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4888 u63 63) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R Z5817 u45 45),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,Z7483,Z1977,Z1977⟩,Z3551⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5052 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R u61 (R Z6311 u28 28) 61),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u106 (R u100 Z2282 100) 106),Z3866⟩,⟨⟨Z454,(R (R Z5404 u53 53) u117 117),Z454,Z454⟩,⟨Z1433,Z6878,Z1433,Z1433⟩,(R Z2660 u116 116),Z4350⟩,⟨⟨(R u7 Z714 7),(R Z5584 u29 29),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1739 100),Z7199,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4702⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4929 u45 45),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5837 u45 45) u63 63),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2022 71),Z7627,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3619⟩,⟨⟨(R u7 Z316 7),Z5266,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1232,Z6716,Z1232,Z1232⟩,Z2435,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z5460 u53 53) u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1577 u29 29) u63 63),Z6928,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,(R u118 (R Z2821 u117 117) 118),(R Z4410 u29 29)⟩,⟨⟨Z799,(R (R Z5639 u53 53) u117 117),Z799,Z799⟩,⟨(R u100 Z1792 100),(R Z7249 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z3318,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4977 u29 29),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R (R Z5857 u53 53) u117 117),Z1088,Z1088⟩,⟨Z2071,(R Z7751 u28 28),Z2071,Z2071⟩,Z3696⟩,⟨⟨(R u7 Z339 7),(R (R Z5308 u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1316,(R Z6754 u28 28),Z1316,Z1316⟩,Z2498,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R Z572 u28 28),Z5506,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1606,(R Z7025 u116 116),Z1606,Z1606⟩,(R Z2877 u117 117),(R (R (R Z4605 u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z849 65),Z5736,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7278,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z3382,(R (R (R Z4809 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5034 u45 45),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R u61 Z6031 61),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7828 u116 116),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3789⟩,⟨⟨(R u1 Z389 1),Z5349,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z6796 u28 28),Z1384,Z1384⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4293⟩,⟨⟨Z663,(R (R Z5563 u29 29) u45 45),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z7080 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2957 121),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨(R u84 Z903 84),(R Z5799 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,Z7420,Z1931,Z1931⟩,Z3454,(R Z4857 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4892 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5824 u45 45) u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R Z7520 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3568⟩,⟨⟨Z270,(R (R Z5204 u53 53) u117 117),Z270,Z270⟩,⟨Z1210,(R u61 Z6347 61),Z1210,Z1210⟩,Z2336,Z3899⟩,⟨⟨Z483,(R (R Z5408 u53 53) u117 117),Z483,Z483⟩,⟨Z1485,Z6895,Z1485,Z1485⟩,(R Z2664 u116 116),(R (R Z4356 u53 53) u117 117)⟩,⟨⟨Z758,Z5606,Z758,Z758⟩,⟨(R u106 Z1746 106),Z7207,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4714 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4938 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z5841,Z1051,Z1051⟩,⟨Z2038,(R Z7651 u28 28),Z2038,Z2038⟩,Z3642⟩,⟨⟨(R u71 Z321 71),(R Z5285 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),Z6731,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2452 u79 79) u107 107),(R (R (R Z4034 u53 53) u76 76) u117 117)⟩,⟨⟨Z548,(R (R (R Z5484 u45 45) u53 53) u117 117),Z548,Z548⟩,⟨Z1583,Z6939,Z1583,Z1583⟩,Z2856,(R (R Z4420 u29 29) u63 63)⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z5643 u53 53) u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u100 Z1845 100),(R Z7254 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3327,(R (R Z4776 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4988,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u118 Z1109 118),(R Z5861 u63 63),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2076,(R Z7762 u28 28),Z2076,Z2076⟩,Z3756⟩,⟨⟨(R u7 Z343 7),(R (R Z5323 u53 53) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6761,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R Z2505 u128 128),Z4194⟩,⟨⟨Z631,(R (R (R Z5517 u29 29) u53 53) u117 117),Z631,Z631⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7043 u28 28),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2897,(R Z4610 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5741,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,Z7287,Z1871,Z1871⟩,Z3388,(R (R Z4823 u29 29) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5040,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1163 71),(R u61 Z6079 61),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2194,Z3828⟩,⟨⟨(R u65 Z418 65),(R Z5383 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z6839 u28 28),Z1389,Z1389⟩,Z2613,(R (R Z4299 u53 53) u117 117)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5569 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z7146,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4678 u53 53) u117 117)⟩,⟨⟨Z907,(R (R (R Z5803 u53 53) u107 107) u117 117),Z907,Z907⟩,⟨(R (R Z1949 u46 46) u54 54),Z7440,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3498,(R (R Z4873 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4897 u63 63) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5828 u45 45) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),(R Z7566 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3579⟩,⟨⟨Z291,(R Z5221 u63 63),Z291,Z291⟩,⟨(R u84 Z1219 84),(R u61 (R Z6495 u28 28) 61),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R Z2346 u110 110) u125 125),Z3967⟩,⟨⟨(R Z487 u76 76),(R (R Z5412 u53 53) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6903,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2677,(R Z4370 u29 29)⟩,⟨⟨Z771,(R (R (R Z5628 u45 45) u53 53) u117 117),Z771,Z771⟩,⟨(R u100 Z1754 100),(R Z7217 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z3256,(R Z4726 u63 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4948 u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5846 u63 63),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2055 u36 36),(R Z7696 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3651⟩,⟨⟨(R u71 Z328 71),(R (R Z5294 u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z6738 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2475 u46 46) u64 64),(R Z4042 u76 76)⟩,⟨⟨Z555,Z5496,Z555,Z555⟩,⟨Z1590,(R Z6980 u116 116),Z1590,Z1590⟩,Z2860,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨Z811,(R (R Z5648 u53 53) u117 117),Z811,Z811⟩,⟨(R u100 Z1851 100),Z7266,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3339,(R (R Z4783 u63 63) u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z5008 u53 53) u117 117),Z87,Z87⟩,⟨(R u118 Z1121 118),(R Z5867 u63 63),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7767 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3762⟩,⟨⟨(R u71 Z363 71),(R (R Z5332 u29 29) u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z6780,Z1341,Z1341⟩,(R u121 Z2542 121),(R (R Z4240 u53 53) u117 117)⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5538 u29 29) u53 53) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1640,Z7064,Z1640,Z1640⟩,(R (R Z2904 u54 54) u64 64),(R Z4628 u45 45)⟩,⟨⟨Z884,(R (R Z5748 u53 53) u117 117),Z884,Z884⟩,⟨Z1908,Z7293,Z1908,Z1908⟩,Z3428,(R (R (R Z4834 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5044,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u71 Z1171 71),(R u61 (R Z6195 u28 28) 61),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2213 u41 41) u59 59),Z3854⟩,⟨⟨(R u65 Z427 65),(R Z5391 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z6845 u28 28),Z1393,Z1393⟩,Z2632,Z4306⟩,⟨⟨Z689,(R Z5575 u29 29),Z689,Z689⟩,⟨(R u65 Z1701 65),Z7158,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3055 121),Z4688⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5807 u53 53) u107 107) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u118 Z1956 118),(R Z7449 u28 28),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3506,(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4901 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5833 u45 45) u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),(R (R Z7595 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3611⟩,⟨⟨Z296,(R Z5233 u29 29),Z296,Z296⟩,⟨(R u84 Z1225 84),(R u61 (R Z6559 u28 28) 61),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2408,(R Z3986 u76 76)⟩,⟨⟨Z500,(R Z5416 u63 63),Z500,Z500⟩,⟨Z1553,Z6911,Z1553,Z1553⟩,(R u126 (R u118 Z2813 118) 126),(R Z4402 u29 29)⟩,⟨⟨Z777,Z5635,Z777,Z777⟩,⟨Z1779,(R Z7225 u116 116),Z1779,Z1779⟩,(R (R Z3260 u125 125) u128 128),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4971 u29 29) u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5850,Z1076,Z1076⟩,⟨(R u100 Z2062 100),(R (R Z7739 u28 28) u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3679⟩,⟨⟨Z334,(R (R Z5299 u53 53) u117 117),Z334,Z334⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6750,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R (R Z2480 u46 46) u64 64),Z4062⟩,⟨⟨Z564,(R Z5502 u63 63),Z564,Z564⟩,⟨(R Z1600 u79 79),(R Z6997 u28 28),(R Z1600 u79 79),(R Z1600 u79 79)⟩,(R Z2873 u117 117),Z4546⟩,⟨⟨(R u65 Z840 65),(R Z5723 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),Z7274,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3357,(R Z4792 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5871 u53 53) u63 63) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2166 106),(R Z7806 u116 116),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3778⟩,⟨⟨(R u71 Z368 71),(R (R Z5339 u29 29) u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z6788,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,Z2560,(R Z4258 u29 29)⟩,⟨⟨Z652,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z652,Z652⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7072 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u118 Z2920 118),(R (R (R Z4636 u45 45) u53 53) u117 117)⟩,⟨⟨Z895,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z895,Z895⟩,⟨(R Z1923 u117 117),(R Z7401 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3439,(R (R Z4850 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5048,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R u61 Z6231 61),Z1182,Z1182⟩,Z2252,Z3861⟩,⟨⟨Z436,Z5397,Z436,Z436⟩,⟨(R u84 Z1425 84),Z6866,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2652,Z4326⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5580 u29 29) u63 63),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,Z7191,Z1712,Z1712⟩,Z3071,(R (R Z4694 u53 53) u117 117)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1963,Z7470,Z1963,Z1963⟩,Z3534,(R Z4883 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4889 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,(R (R (R Z5819 u45 45) u53 53) u117 117),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z7484 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3563⟩,⟨⟨Z247,(R (R (R Z5053 u53 53) u63 63) u117 117),Z247,Z247⟩,⟨(R Z1205 u20 20),(R u61 Z6323 61),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u100 Z2285 100),Z3868⟩,⟨⟨Z472,Z5405,Z472,Z472⟩,⟨(R u84 Z1435 84),(R Z6879 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2661 u116 116),(R (R Z4353 u53 53) u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5585 u29 29) u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z7200 u116 116),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,Z3107,(R Z4706 u63 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4930,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5838,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z7628 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3620⟩,⟨⟨(R u7 Z317 7),(R Z5278 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z6723,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2441,(R (R Z4018 u45 45) u76 76)⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z5462,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R (R Z1579 u29 29) u63 63),Z6932,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,Z2825,(R Z4412 u29 29)⟩,⟨⟨Z800,Z5640,Z800,Z800⟩,⟨(R u100 Z1794 100),(R Z7250 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z3319,(R (R Z4750 u63 63) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4985,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5858 u53 53) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2073 100),(R (R Z7752 u28 28) u116 116),(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3716⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1317,Z6757,Z1317,Z1317⟩,(R (R Z2501 u110 110) u128 128),Z4110⟩,⟨⟨Z599,(R Z5507 u63 63),Z599,Z599⟩,⟨Z1614,Z7038,Z1614,Z1614⟩,Z2878,(R (R (R Z4606 u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z851 65),Z5738,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7281 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z3384,(R (R (R Z4818 u29 29) u45 45) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5035 u45 45) u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R u61 Z6039 61),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7832 u116 116),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3799⟩,⟨⟨(R u1 Z392 1),(R Z5365 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z6808 u28 28),Z1385,Z1385⟩,(R (R Z2586 u54 54) u58 58),Z4294⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5564 u29 29) u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R Z7093 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2961 121),(R (R Z4660 u53 53) u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z5800 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1937,(R Z7421 u116 116),Z1937,Z1937⟩,Z3455,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4893 u63 63) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z5825 u45 45),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),(R Z7527 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3569⟩,⟨⟨Z287,(R Z5207 u63 63),Z287,Z287⟩,⟨(R u84 Z1213 84),(R u61 (R Z6363 u28 28) 61),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2342 u110 110) u125 125),Z3911⟩,⟨⟨(R u106 Z484 106),Z5409,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1487,Z6896,Z1487,Z1487⟩,Z2667,Z4362⟩,⟨⟨Z764,(R (R (R Z5621 u53 53) u107 107) u117 117),Z764,Z764⟩,⟨(R u106 (R u100 Z1749 100) 106),Z7208,(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4941,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R Z5842 u63 63),Z1054,Z1054⟩,⟨Z2044,(R Z7692 u28 28),Z2044,Z2044⟩,Z3644⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5288 u45 45) u53 53) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),Z6732,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2453 u79 79) u107 107),(R (R (R Z4035 u53 53) u76 76) u117 117)⟩,⟨⟨Z550,(R (R Z5490 u53 53) u117 117),Z550,Z550⟩,⟨Z1584,Z6942,Z1584,Z1584⟩,Z2857,(R Z4434 u107 107)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5644,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u100 Z1846 100),(R (R Z7255 u28 28) u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3333,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4989,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u118 Z1112 118),(R Z5862 u63 63),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2080,(R Z7763 u28 28),Z2080,Z2080⟩,Z3759⟩,⟨⟨(R u7 Z344 7),Z5325,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6762 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R (R Z2506 u110 110) u128 128),(R Z4200 u29 29)⟩,⟨⟨Z632,(R Z5518 u29 29),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7049,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R Z2899 u54 54) u64 64),(R Z4614 u107 107)⟩,⟨⟨Z859,(R Z5742 u63 63),Z859,Z859⟩,⟨Z1898,(R Z7288 u116 116),Z1898,Z1898⟩,Z3422,(R (R Z4824 u29 29) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5041 u63 63),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),(R (R u61 Z6095 61) u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2198,Z3829⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5386 u53 53) u107 107) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z6840 u28 28),Z1390,Z1390⟩,Z2619,(R (R Z4300 u53 53) u117 117)⟩,⟨⟨Z679,(R Z5572 u29 29),Z679,Z679⟩,⟨(R u65 Z1695 65),Z7147,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z3045 121),(R (R Z4679 u53 53) u117 117)⟩,⟨⟨Z910,(R Z5804 u107 107),Z910,Z910⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7444 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3500,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4898 u53 53) u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),(R Z5829 u45 45),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R Z7592 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3606⟩,⟨⟨Z293,(R (R Z5227 u29 29) u45 45),Z293,Z293⟩,⟨(R u84 Z1220 84),(R u61 (R Z6539 u28 28) 61),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2347 u125 125),(R Z3971 u63 63)⟩,⟨⟨Z493,(R (R Z5413 u53 53) u117 117),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6907 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4386 u29 29) u107 107)⟩,⟨⟨Z774,(R Z5629 u45 45),Z774,Z774⟩,⟨(R u106 Z1756 106),Z7220,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z3257,(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4949,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u117 117),(R (R Z5847 u53 53) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u100 Z2057 100),(R Z7732 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3672⟩,⟨⟨(R u71 Z329 71),Z5296,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z6744,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4046 u63 63) u76 76)⟩,⟨⟨Z557,Z5497,Z557,Z557⟩,⟨Z1592,(R Z6982 u28 28),Z1592,Z1592⟩,Z2868,Z4462⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5649 u53 53) u63 63) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),Z7267,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3351,(R (R Z4785 u29 29) u76 76)⟩⟩,⟨⟨⟨Z88,Z5010,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5868 u63 63),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3763⟩,⟨⟨(R u71 Z364 71),(R Z5334 u29 29),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,Z6782,Z1358,Z1358⟩,(R u121 Z2547 121),Z4246⟩,⟨⟨(R Z647 u79 79),(R Z5540 u29 29),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1649,Z7068,Z1649,Z1649⟩,(R u118 Z2907 118),(R Z4630 u45 45)⟩,⟨⟨(R u84 Z891 84),(R (R (R Z5749 u53 53) u63 63) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u117 117),Z7300,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3433,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5045,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R u61 Z6199 61),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2242,Z3858⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5393 u45 45) u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1421,(R (R Z6846 u28 28) u116 116),Z1421,Z1421⟩,(R (R Z2634 u49 49) u59 59),(R Z4310 u63 63)⟩,⟨⟨(R Z700 u110 110),(R (R Z5576 u29 29) u63 63),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),(R Z7172 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3057 121),(R Z4689 u63 63)⟩,⟨⟨(R Z940 u20 20),(R Z5808 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z7450 u28 28),Z1957,Z1957⟩,Z3517,(R (R Z4880 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4902 u63 63) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z7596 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3613⟩,⟨⟨Z297,Z5240,Z297,Z297⟩,⟨(R u84 Z1226 84),(R (R u61 (R Z6563 u28 28) 61) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2427 u45 45) u63 63),(R Z3990 u76 76)⟩,⟨⟨Z503,(R (R (R Z5427 u29 29) u53 53) u117 117),Z503,Z503⟩,⟨Z1558,Z6912,Z1558,Z1558⟩,(R u126 (R u118 Z2815 118) 126),(R (R (R Z4406 u29 29) u53 53) u117 117)⟩,⟨⟨Z778,Z5636,Z778,Z778⟩,⟨Z1782,Z7226,Z1782,Z1782⟩,(R (R Z3261 u125 125) u128 128),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4973 u29 29),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z5851 u63 63),Z1077,Z1077⟩,⟨(R u100 Z2067 100),(R (R Z7746 u28 28) u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3689⟩,⟨⟨(R u7 Z335 7),Z5301,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6751,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2485,(R Z4086 u107 107)⟩,⟨⟨(R Z569 u28 28),(R (R Z5503 u53 53) u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1603 u79 79),(R (R Z6999 u28 28) u116 116),(R Z1603 u79 79),(R Z1603 u79 79)⟩,(R Z2874 u117 117),(R (R Z4590 u45 45) u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5726 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),Z7275,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3359,(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5030 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5872 u63 63),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u106 Z2171 106),(R Z7810 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3780⟩,⟨⟨(R u71 Z369 71),Z5346,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,Z6789,Z1372,Z1372⟩,Z2576,Z4262⟩,⟨⟨Z653,(R (R Z5556 u29 29) u107 107),Z653,Z653⟩,⟨(R Z1657 u128 128),Z7075,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2929 u116 116) u128 128),(R Z4640 u45 45)⟩,⟨⟨Z899,(R (R Z5793 u45 45) u107 107),Z899,Z899⟩,⟨Z1924,(R Z7413 u28 28),Z1924,Z1924⟩,Z3441,(R (R Z4851 u45 45) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5049,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1191,(R u61 Z6247 61),Z1191,Z1191⟩,Z2261,Z3862⟩,⟨⟨Z440,(R (R Z5399 u53 53) u117 117),Z440,Z440⟩,⟨Z1427,(R Z6867 u116 116),Z1427,Z1427⟩,Z2656,(R Z4334 u107 107)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5581 u29 29) u53 53) u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z7192 u28 28),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨(R u84 Z947 84),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u118 Z1966 118),Z7471,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3545,(R (R (R Z4885 u53 53) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4890 u53 53) u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R (R Z5822 u45 45) u63 63),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),(R Z7488 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3564⟩,⟨⟨Z267,Z5054,Z267,Z267⟩,⟨(R Z1207 u20 20),(R u61 Z6335 61),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2332,Z3875⟩,⟨⟨(R u106 Z473 106),Z5406,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1438 84),Z6887,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2662 u116 116),(R (R Z4354 u53 53) u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5586 u29 29) u63 63),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1741 100),Z7202,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4710 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4933 u53 53) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5839 u53 53) u117 117),Z1023,Z1023⟩,⟨Z2024,(R Z7641 u116 116),Z2024,Z2024⟩,Z3633⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1268 121),Z6725,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2449 u79 79) u107 107),(R Z4026 u76 76)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z5477 u53 53) u107 107) u117 117),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1580,(R Z6936 u28 28),Z1580,Z1580⟩,Z2832,(R Z4414 u29 29)⟩,⟨⟨Z804,Z5641,Z804,Z804⟩,⟨(R u100 Z1797 100),(R Z7252 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z3322,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5859 u53 53) u63 63) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z2074 100),(R Z7753 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3719⟩,⟨⟨(R u7 Z341 7),Z5310,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1322,Z6759,Z1322,Z1322⟩,(R (R Z2503 u110 110) u128 128),Z4114⟩,⟨⟨(R Z621 u45 45),(R Z5515 u29 29),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7039,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2885,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5739 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 Z1869 100) u116 116),Z7284,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z3385,(R (R Z4820 u29 29) u76 76)⟩⟩,⟨⟨⟨Z141,Z5036,Z141,Z141⟩,⟨(R u71 Z1158 71),(R u61 Z6043 61),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7848 u116 116),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3823⟩,⟨⟨(R u1 Z398 1),(R (R Z5369 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,Z6814,Z1387,Z1387⟩,(R u118 Z2605 118),(R (R Z4297 u53 53) u117 117)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5565 u29 29) u45 45) u63 63),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z7105 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2962 121),Z4674⟩,⟨⟨(R u84 Z905 84),(R (R Z5801 u63 63) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7427,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3458,(R (R Z4871 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R Z5826 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),(R (R Z7529 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3570⟩,⟨⟨Z288,(R (R Z5218 u53 53) u117 117),Z288,Z288⟩,⟨(R u84 Z1215 84),(R u61 (R Z6411 u28 28) 61),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2344 u110 110) u125 125),Z3915⟩,⟨⟨(R u106 Z485 106),Z5410,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1490,Z6897,Z1490,Z1490⟩,Z2668,(R Z4365 u63 63)⟩,⟨⟨Z765,(R Z5623 u107 107),Z765,Z765⟩,⟨(R u106 (R u100 Z1752 100) 106),Z7209,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,Z3254,(R (R (R Z4719 u53 53) u63 63) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4944 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,(R (R Z5843 u53 53) u117 117),Z1060,Z1060⟩,⟨(R Z2052 u36 36),(R Z7693 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3645⟩,⟨⟨(R u71 Z325 71),(R Z5289 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z6733,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,(R (R (R Z4036 u53 53) u76 76) u117 117)⟩,⟨⟨Z551,Z5494,Z551,Z551⟩,⟨Z1586,(R Z6944 u116 116),Z1586,Z1586⟩,Z2858,(R Z4438 u45 45)⟩,⟨⟨(R Z808 u79 79),(R Z5646 u63 63),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u100 Z1848 100),(R Z7256 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3335,(R (R (R Z4780 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4990 u63 63),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5864 u53 53) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7764 u28 28) u116 116),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3760⟩,⟨⟨(R u71 Z361 71),(R Z5326 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6763,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2535 121),Z4230⟩,⟨⟨Z635,(R Z5519 u29 29),Z635,Z635⟩,⟨Z1637,Z7050,Z1637,Z1637⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4618 u63 63) u107 107)⟩,⟨⟨Z864,Z5744,Z864,Z864⟩,⟨Z1899,(R Z7290 u116 116),Z1899,Z1899⟩,Z3425,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5042,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u71 Z1167 71),(R u61 Z6175 61),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2207,Z3830⟩,⟨⟨(R u65 Z422 65),(R Z5387 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z6841 u28 28),Z1391,Z1391⟩,Z2620,Z4301⟩,⟨⟨Z680,(R (R (R Z5573 u29 29) u53 53) u117 117),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z7150 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3046 121),Z4682⟩,⟨⟨Z915,(R Z5805 u107 107),Z915,Z915⟩,⟨Z1951,(R Z7445 u28 28),Z1951,Z1951⟩,Z3501,(R (R (R Z4875 u63 63) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R (R Z5831 u45 45) u63 63),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2012 71),(R Z7593 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3609⟩,⟨⟨Z294,(R Z5228 u29 29),Z294,Z294⟩,⟨(R u84 Z1221 84),(R u61 (R Z6543 u28 28) 61),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2401,(R Z3974 u76 76)⟩,⟨⟨Z497,(R (R (R Z5414 u53 53) u63 63) u117 117),Z497,Z497⟩,⟨(R (R Z1498 u94 94) u125 125),Z6909,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u118 Z2809 118) 126),(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z775,Z5632,Z775,Z775⟩,⟨(R u106 Z1758 106),Z7223,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R Z3258 u125 125) u128 128),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4951 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),(R (R Z5848 u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2058,(R Z7736 u28 28),Z2058,Z2058⟩,Z3675⟩,⟨⟨(R u71 Z332 71),(R Z5297 u63 63),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1282,Z6745,Z1282,Z1282⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4048 u63 63) u76 76)⟩,⟨⟨Z559,(R Z5498 u63 63),Z559,Z559⟩,⟨Z1594,(R Z6990 u116 116),Z1594,Z1594⟩,Z2869,(R Z4466 u63 63)⟩,⟨⟨(R u1 Z817 1),(R Z5651 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1855 100),(R Z7270 u116 116),(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3352,(R Z4788 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R (R Z5869 u53 53) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z7779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3764⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5336 u29 29) u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z6783 u28 28),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,(R u121 Z2548 121),(R Z4252 u63 63)⟩,⟨⟨(R Z649 u79 79),(R (R Z5541 u29 29) u63 63),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7069,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u118 Z2908 118),(R (R (R Z4634 u45 45) u53 53) u117 117)⟩,⟨⟨(R u84 Z892 84),Z5750,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1921 u117 117),Z7303,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3434,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5046 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R u61 Z6219 61),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2248,Z3859⟩,⟨⟨(R u65 Z430 65),(R Z5394 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1422 84),Z6857,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R Z2635 u49 49) u59 59),(R Z4314 u29 29)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5577 u29 29) u53 53) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z7181,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3059 121),(R Z4690 u63 63)⟩,⟨⟨(R Z942 u20 20),(R (R Z5810 u63 63) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u118 Z1960 118),(R (R Z7451 u28 28) u116 116),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3530,(R (R Z4881 u45 45) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4903 u63 63) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5835 u45 45),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),Z7615,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3615⟩,⟨⟨Z298,(R (R Z5243 u53 53) u117 117),Z298,Z298⟩,⟨(R u84 Z1227 84),Z6713,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2429,(R (R Z3994 u29 29) u76 76)⟩,⟨⟨Z514,(R (R Z5439 u53 53) u117 117),Z514,Z514⟩,⟨Z1559,(R Z6915 u116 116),Z1559,Z1559⟩,(R u126 (R u118 Z2816 118) 126),(R (R (R Z4407 u29 29) u53 53) u117 117)⟩,⟨⟨Z779,(R Z5637 u63 63),Z779,Z779⟩,⟨(R Z1787 u36 36),Z7244,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3263 u125 125),(R (R (R Z4747 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4975 u29 29) u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5853 u53 53) u117 117),Z1079,Z1079⟩,⟨(R u100 Z2068 100),(R Z7749 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3691⟩,⟨⟨(R u7 Z337 7),Z5304,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z6752,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2487,Z4098⟩,⟨⟨(R Z570 u28 28),(R (R Z5504 u53 53) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1604 u79 79),(R Z7000 u28 28),(R Z1604 u79 79),(R Z1604 u79 79)⟩,(R Z2875 u117 117),(R Z4598 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z7276 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z3373,(R (R (R Z4795 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5032 u45 45) u53 53) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R u61 Z5963 61),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u106 Z2177 106),(R Z7821 u116 116),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3782⟩,⟨⟨(R u71 Z370 71),Z5347,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,Z6790,Z1373,Z1373⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R Z4278 u107 107)⟩,⟨⟨Z654,(R (R Z5560 u29 29) u45 45),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),Z7078,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u121 Z2955 121),(R (R Z4646 u45 45) u63 63)⟩,⟨⟨(R u84 Z901 84),(R Z5796 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1925,Z7416,Z1925,Z1925⟩,Z3443,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5050 u63 63),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,(R u61 Z6275 61),Z1197,Z1197⟩,(R u106 (R u100 Z2279 100) 106),Z3863⟩,⟨⟨Z443,Z5400,Z443,Z443⟩,⟨(R u84 Z1429 84),Z6869,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2657,(R Z4338 u45 45)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5582 u29 29) u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7195,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z4696 u53 53) u117 117)⟩,⟨⟨(R u84 Z948 84),(R Z5814 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u118 Z1969 118),(R Z7472 u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3547,(R Z4886 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21981 ok21981)
