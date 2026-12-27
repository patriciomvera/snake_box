import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37387 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260753) (lf 720660606935629850) (lf 155653)) (node (lf 1302559) (lf 864776895999770652) (lf 1302559) (lf 1302559)) (node (lf 1581232) (lf 8855355989767643299894) (lf 1581232) (lf 1581232)) (node (lf 15101206689) (lf 1117019159478976596) (lf 15101206689) (lf 15101206689))) (node (node (lf 10268844169) (lf 1008908580441292858) (lf 7453367401470543560740) (lf 10268844169)) (node (lf 1351717) (lf 810742495758942252) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1026922976333430842) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411765419) (lf 9371981940512506298464) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11879456909) (lf 1117018061242564708) (lf 130855843250256) (lf 11879456909)) (node (lf 26941055131685) (lf 8486529189186280128556) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8412724209487914467392) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859795) (lf 8191237149027105013768) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 112160387203096) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (node (lf 16644776088) (lf 1144050653250650184) (lf 16644776088) (lf 16644776088)) (node (lf 3195157) (lf 8191075026037589147668) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3252619) (lf 118757591285786) (lf 1204359)) (node (lf 14966579351) (lf 1144000075715379228) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 128655075131446) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 126458870415456) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 123151745351691) (lf 882796790993633318) (lf 81000834017446539126980612)) (node (lf 15369412773) (lf 7084387488397454164012) (lf 15369412773) (lf 15369412773)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 9372063007504822370404) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10134659219) (lf 8633778871607937433624) (lf 999910174259494974) (lf 10134659219)) (node (lf 1433647) (lf 9150404814656219037748) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 1053954470104891464) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 84671790792716) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 126454038577176) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148162708) (lf 9150611980239078457396) (lf 12148162708) (lf 12148162708)) (node (lf 120410684874907) (lf 139651667968076) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326235) (lf 118757188632596) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 1116976279800709144) (lf 114359947362336) (lf 2483134469)) (node (lf 88521357631641) (lf 119857237147676) (lf 88521357631641) (lf 88521357631641)) (node (lf 97926090784102505085681668) (lf 8634103147273783115830) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 531485236082262054) (lf 139653681234026) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 385041) (lf 126452897726548) (lf 11811668016) (lf 385041)) (node (lf 11879637157) (lf 1144008871808401452) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082885) (lf 105558754000960) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994831) (lf 7969660047360073564168) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801155093) (lf 9371756720948718764056) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 1450033) (lf 1008905279020531764) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 15435874376) (lf 6107586627) (lf 6107586627)) (node (lf 140204243271902) (lf 7453250294686092181516) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 85232590957988797898440714) (lf 9150666008041444212760) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1107986125593821334) (lf 8412553067204515938358) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451359) (lf 9371981929517390020684) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 1116987273641295879) (lf 8781650066171335786528) (lf 73735)) (node (lf 8265006124671624773784) (lf 9150593952646429409308) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 98531217785703672605851654) (lf 8486367067296275890234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040039) (lf 9150621008329054142554) (lf 2040039) (lf 2040039))) (node (node (lf 1695903) (lf 16644104312) (lf 111063828348996) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 125355869110316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1053947873035190336) (lf 5302214727) (lf 5302214727)) (node (lf 7583957040) (lf 107761266884616) (lf 7583957040) (lf 7583957040))) (node (node (lf 810733704834072708) (lf 8412580072309605793816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11879686289) (lf 12080283700) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 1117015860944044104) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 7305793435686459179020) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 8486313007608072929308) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 12214403126) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690018385) (lf 1053962166686400596) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227973) (lf 111060741341206) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 7453223280784909303834) (lf 155659)) (node (lf 6375612447) (lf 8633941003393546321948) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 981884780365381686) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1144042956669141076) (lf 6913040483) (lf 6913040483))) (node (node (lf 352267) (lf 1116994971498381370) (lf 93469628776486) (lf 352267)) (node (lf 55528894341157) (lf 9150395803058917769260) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829174317131) (lf 1116994970223018042) (lf 58829174317131) (lf 58829174317131)) (node (lf 129207784521898) (lf 9150666047623862812768) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 891820483057057854) (lf 14026940553)) (node (lf 26391299309604) (lf 9371972904725949218860) (lf 26391299309604) (lf 26391299309604)) (node (lf 62127843434569) (lf 8855464081656258527296) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 7969930263337716285448) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 9150503878454858579992) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388643) (lf 8634058110177997701172) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 1035940071327039564) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326229) (lf 7453250299084138692628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 112159246352395) (lf 7674755346455666966554) (lf 1335435)) (node (lf 53330676293663) (lf 8633995046589074866204) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336097181763) (lf 8265123229802647207990) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 139653010145376) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 136347495497735) (lf 107763548586026) (lf 112711552868493)) (node (lf 125906229436549) (lf 864785692092792876) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058124478226456714) (lf 8486529196882861523002) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291503) (lf 9150666050922397696102) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 999917870841004094) (lf 10403111059)) (node (lf 7449485359) (lf 8043618184630142189620) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 688200) (lf 132505178579089) (lf 132505178579089)) (node (lf 991350) (lf 87970325725196) (lf 991350) (lf 991350))) (node (node (lf 972865490711134356) (lf 139648178307096) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499191) (lf 9150620987438333214772) (lf 1499191) (lf 1499191)) (node (lf 1794205) (lf 8412724216084984234060) (lf 1794205) (lf 1794205)) (node (lf 3277089) (lf 909808493555859476) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 85770967351324) (lf 909815090625626144) (lf 4630814725)) (node (lf 123708011454623) (lf 128653330300956) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 8855473083357955145782) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 8412724223781565628506) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187979) (lf 136347495596043) (lf 114361021104176) (lf 1187979)) (node (lf 1450151) (lf 8633995055385167888428) (lf 1450151) (lf 1450151)) (node (lf 112713566560397) (lf 1035933474257174592) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 7453178234893030866952) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 819738700702728216) (lf 8781650092559614853200) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 1080962874132201524) (lf 62126769446957) (lf 62126769446957)) (node (lf 119860928987282) (lf 17046683720) (lf 119860928987282) (lf 119860928987282)) (node (lf 140204243271902) (lf 107761535320076) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 34088820293674) (lf 864791188845625398) (lf 34088820293674) (lf 34088820293674)) (node (lf 12913288357382577569822) (lf 9372062994310682837068) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178801) (lf 84672461881366) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 12080021515) (lf 96768029491236) (lf 1122439)) (node (lf 1335331) (lf 8855464061865049227292) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 12482838586) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040049) (lf 9371999951612480929882) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 130855037943876) (lf 1140957193)) (node (lf 129204361732267) (lf 139649520484396) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 123158187999296) (lf 7449731143) (lf 7449731143)) (node (lf 16174948529) (lf 118756383326216) (lf 16174948529) (lf 16174948529))) (node (node (lf 10256524826167014998022) (lf 9371810764144247308312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 1035926877187506228) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287234073) (lf 1080989262411497544) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 82473304375316) (lf 3195149) (lf 3195149))) (node (node (lf 17594132365324) (lf 9371756723147742019612) (lf 17594132365324) (lf 17594132365324)) (node (lf 69823216705591) (lf 1035927976699035702) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332622901328) (lf 1026943867054456916) (lf 53332622901328) (lf 53332622901328)) (node (lf 3162439) (lf 130851950936086) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3211615) (lf 7453250302382673575962) (lf 548883)) (node (lf 4228112407) (lf 10469572636) (lf 4228112407) (lf 4228112407)) (node (lf 3615931174303144902723) (lf 1053942375477051446) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 6913024067) (lf 123159932829786) (lf 6913024067) (lf 6913024067))) (node (node (lf 1400971) (lf 112159246352456) (lf 11140579366) (lf 1400971)) (node (lf 11611185315) (lf 7527091331768779194412) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 125356808634426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 8855473108646722584676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674638256168252833928) (lf 6715317487938654404632) (lf 999906875724562494) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 9372062976718496792620) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192781) (lf 9371981922920320254016) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 666609714825691148) (lf 8523800679) (lf 8523800679))) (node (node (lf 48930482233353) (lf 1035911484024717336) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 51683154083866) (lf 1144026463994544204) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277079) (lf 7674638249566820237332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 702645114081869848) (lf 7453250305681208459296) (lf 1597603)) (node (lf 53328528777233) (lf 981870486714220572) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021443) (lf 8855419040162426601526) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778552356) (lf 136354743648356) (lf 6778552356) (lf 6778552356))) (node (node (lf 6346382602072256233604) (lf 981896878281670732) (lf 118758665027626) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 94563637723180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 9371972912422530613306) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 9372026982006338224234) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 4228243495) (lf 9150422829054728552500) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 126450682986568) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712122584) (lf 7969714092754625363980) (lf 16712122584) (lf 16712122584))) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 531458844581576742) (lf 9371999930721760002100) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 123159933714588) (lf 9371954907919625748556) (lf 123159933714588) (lf 123159933714588)) (node (lf 3227941) (lf 7969876226739257507860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 1116978477548142599) (lf 7674728328156437577760) (lf 13221568645)) (node (lf 106113677893777) (lf 8412697168098940895260) (lf 106113677893777) (lf 106113677893777)) (node (lf 125357547602052) (lf 9371999931821271629878) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805726941351) (lf 9150593986731289870426) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 14630871130) (lf 13153894462) (lf 1695889)) (node (lf 1351817) (lf 1026915279752036396) (lf 1351817) (lf 1351817)) (node (lf 14027432077) (lf 918839882737614912) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762365821102) (lf 90169080578056) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339626131) (lf 9371765728147973521432) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494649641645491191824) (lf 112162266251316) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48384216547396) (lf 1053962166686400584) (lf 48384216547396) (lf 48384216547396)) (node (lf 3252619) (lf 118756651761676) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550815914) (lf 8265006136212335362102) (lf 12550815914) (lf 12550815914)) (node (lf 140202699612319) (lf 15435874388) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309873) (lf 7453223278585886048278) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 100060390408203) (lf 114360215797796) (lf 1122313)) (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 1080966172667084858) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 8486529217773582450784) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 1117012562409111563) (lf 122059079008326) (lf 2214731785)) (node (lf 129205167055019) (lf 8634058105779951190060) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 131954281152576) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 891787497708175368) (lf 974899) (lf 974899))) (node (node (lf 100615985504407) (lf 981868287690866712) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 1144013269855010868) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691900407449987481624) (lf 1080990361923141704) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3326221) (lf 84672327663636) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 96114251522628260181950494) (lf 1144014369366540342) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321433) (lf 1144037459110920276) (lf 15101321433) (lf 15101321433)) (node (lf 3293511) (lf 7453376400973216923670) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 10335272986) (lf 1138821)) (node (lf 10805829783) (lf 1035913683047874588) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 119858981978166) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 131956025983066) (lf 15772459235) (lf 15772459235))) (node (node (lf 42333143932933) (lf 9328820296) (lf 114360350015526) (lf 42333143932933)) (node (lf 12148121765) (lf 8412535047308448284716) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 139650460008506) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 9150639028225121796196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5570207763) (lf 85772107743256) (lf 999907975236206654) (lf 5570207763)) (node (lf 96768634470564) (lf 100067638165556) (lf 96768634470564) (lf 96768634470564)) (node (lf 101553310987325458780586000) (lf 112155823800392) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929289) (lf 1143997876692221976) (lf 88520954929289) (lf 88520954929289)) (node (lf 29140413874196) (lf 9371954894725486215220) (lf 29140413874196) (lf 29140413874196)) (node (lf 14967070875) (lf 126457528238156) (lf 14967070875) (lf 14967070875)) (node (lf 3195163) (lf 107762072190996) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 10201686040) (lf 10737926176) (lf 1409359877)) (node (lf 87045020344130017658339344) (lf 1053928081825890332) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042054213) (lf 8634085132875273601078) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 136354877866086) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 1117004865827602439) (lf 972870983906476074) (lf 7527046286980775231620)) (node (lf 12282290339) (lf 1026915279751938092) (lf 12282290339) (lf 12282290339)) (node (lf 43985633099844) (lf 9371999934020294885434) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507192058031) (lf 7453115184498247565320) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004465171) (lf 8412526029114077249560) (lf 8191327254005001420868) (lf 29139004465171)) (node (lf 16040468655) (lf 918833285130944564) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 139646433132616) (lf 1728595) (lf 1728595)) (node (lf 69826908110942) (lf 91268860657676) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 50031738707987) (lf 9371954879332323426328) (lf 50031738707987) (lf 50031738707987)) (node (lf 135252212596902) (lf 837769591081353270) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332690034719) (lf 9150611993433217990732) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 7674755343157132083220) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 981879286095626284) (lf 7969903254934091546656) (lf 11074183301)) (node (lf 123708011454617) (lf 8412724189696705167388) (lf 123708011454617) (lf 123708011454617)) (node (lf 56629748359235) (lf 864793388674187322) (lf 56629748359235) (lf 56629748359235)) (node (lf 16711999717) (lf 8855464095949909688410) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302663) (lf 15435874315) (lf 14496235582) (lf 1302663)) (node (lf 25841543503907) (lf 1116987273641623596) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465227) (lf 9150503900445091135552) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 93467615510536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 9150422813661565763608) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030849709) (lf 8633995059783214399540) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 1026943867054456904) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 909804095509348364) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 9150449851752004452406) (lf 102816283967642) (lf 102816283967642)) (node (lf 9371954918371161129118) (lf 17046683732) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 7453277321781414592534) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205143286557491204) (lf 1144014370239397942) (lf 909817289648881700) (lf 9740205143286557491204)) (node (lf 15235080355) (lf 9150638988642703196188) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 8412634134196832010298) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830449360938) (lf 9371972933313251541088) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 122059347443786) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 8486511174787770613804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 8412697187890150195264) (lf 16040714443) (lf 16040714443)) (node (lf 64877763379250) (lf 1071931485487349768) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 819742003801809030) (lf 1080947480969412632) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (node (lf 136904298930329) (lf 1117021358502264904) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260687) (lf 720657308400746516) (lf 3260687) (lf 3260687))) (node (node (lf 10805813397) (lf 9150404801462079504412) (lf 10805813397) (lf 10805813397)) (node (lf 4362584096) (lf 8265060179407863906358) (lf 4362584096) (lf 4362584096)) (node (lf 123710025179297) (lf 1117018059967332436) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 8191264178321450680342) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 7305631313796454940698) (lf 286725)) (node (lf 2214846491) (lf 8043645193033766928412) (lf 2214846491) (lf 2214846491)) (node (lf 1581216) (lf 9150503894947532996662) (lf 1581216) (lf 1581216)) (node (lf 123709622460577) (lf 1144040757645852756) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 684626317392527492) (lf 1053944576715079738) (lf 7453376408669798318116) (lf 684626317392527492)) (node (lf 29140078338083) (lf 810742496564248620) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852041) (lf 1035930175722389562) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857656139978) (lf 8855491120846208843872) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 122060286967896) (lf 14026940557)) (node (lf 26941055131661) (lf 8634103141776224976940) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8634085138372831739968) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346069) (lf 8265060162915189489688) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170915) (lf 8265123228703135580212) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007576) (lf 13690896460) (lf 136354476007576) (lf 136354476007576)) (node (lf 3227925) (lf 90169885884436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3187075) (lf 122056126218266) (lf 1335431)) (node (lf 999887088878043286) (lf 918820091528314908) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15235375299) (lf 131953610063926) (lf 15235375299) (lf 15235375299)) (node (lf 15772442819) (lf 128657893703776) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136196747268) (lf 125353386082376) (lf 96768432144426) (lf 81000834017453136196747268)) (node (lf 15369281669) (lf 837764093523214380) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768067) (lf 8412724206189379584058) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324303) (lf 8855491124144743727206) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403094675) (lf 8855139800492854706200) (lf 972891874627551294) (lf 10403094675)) (node (lf 3288719403) (lf 9371765743541136310324) (lf 3288719403) (lf 3288719403)) (node (lf 132505178595533) (lf 1080976068271767624) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144050661371723958) (lf 693631312589963276) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 119307280490633) (lf 128653061865496) (lf 119307280490633) (lf 119307280490633)) (node (lf 99517749035156) (lf 9371972909123995729972) (lf 99517749035156) (lf 99517749035156)) (node (lf 999919527894007962) (lf 8634058123372137234508) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178785) (lf 122055723565076) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 1143997877564981272) (lf 118757993938976) (lf 4630618117)) (node (lf 106113677910173) (lf 123155772080156) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681079912863791333380) (lf 8855464076158700388406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911075) (lf 136355548954736) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 128649974677511) (lf 107763951239216) (lf 647185)) (node (lf 11208532105) (lf 918828887621337132) (lf 11208532105) (lf 11208532105)) (node (lf 14027432139) (lf 12885491776) (lf 14027432139) (lf 14027432139)) (node (lf 131407411994799) (lf 82472499068936) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29139004465157) (lf 6863008534118911098904) (lf 8191291228506517274698) (lf 29139004465157)) (node (lf 35737416622125) (lf 1026919677798449204) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107586579) (lf 15704342600) (lf 6107586579) (lf 6107586579)) (node (lf 17114775790) (lf 7969759128750899150860) (lf 17114775790) (lf 17114775790))) (node (node (lf 85232590957989897410068490) (lf 9372062965723380514840) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8486340043499488362550) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 9150639015030982262860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 8781587009179482718228) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 91270471270436) (lf 188423)) (node (lf 8265006124671624773776) (lf 9371954881531346681884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027736546106405347334) (lf 9150449853951027707962) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16712081637) (lf 9371981937213971415130) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695919) (lf 16644137080) (lf 114362363281476) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 126455380754476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 1116998268757901376) (lf 6375989323) (lf 6375989323)) (node (lf 16175194321) (lf 108860778528776) (lf 16175194321) (lf 16175194321))) (node (node (lf 810733705035423876) (lf 8633941001194523066392) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16174686381) (lf 981883680853753908) (lf 16174686381) (lf 16174686381)) (node (lf 48933972287513) (lf 1144037459110920264) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7453367388276404027404) (lf 3293449) (lf 3293449))) (node (node (lf 17594132414484) (lf 8633886960198017777692) (lf 17594132414484) (lf 17594132414484)) (node (lf 69823350956087) (lf 981884780365283382) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 1080983764853276756) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 114359276273686) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 91269800181786) (lf 286731)) (node (lf 2080595991) (lf 9150449837458353291292) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1008906378532257846) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1117024657037197396) (lf 7181475939) (lf 7181475939))) (node (node (lf 614411) (lf 1144016569262653498) (lf 7453250308979743342630) (lf 614411)) (node (lf 55528894275589) (lf 6863008545114027376684) (lf 55528894275589) (lf 55528894275589)) (node (lf 50032947060803) (lf 1144016568389894202) (lf 50032947060803) (lf 50032947060803)) (node (lf 1071985919098699946) (lf 9372026976508780085344) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 1144050653250650119) (lf 909834881834975294) (lf 11879587985)) (node (lf 26391299309580) (lf 9150620983040286703660) (lf 26391299309580) (lf 26391299309580)) (node (lf 62128917192783) (lf 9150611986836148224064) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 8191291192222633558024) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 10201235480) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 8855419039062914973748) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1053954470104957004) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 96766955749396) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 1105931) (lf 7969732118148251156512) (lf 1597579)) (node (lf 35736342732825) (lf 9150503880653881835548) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530236715075) (lf 8412697182392592056374) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778798148) (lf 126459138850916) (lf 6778798148) (lf 6778798148))) (node (node (lf 95118293049477) (lf 136347495497739) (lf 108863060230186) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 9150449846254446313516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058123378647646346) (lf 8634103149472806371386) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110620845065368920025317422) (lf 9372026979807314968678) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013723795) (lf 774702703623634968) (lf 1071975465952673854) (lf 12013723795)) (node (lf 3154468903) (lf 8264979113515059462196) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353681) (lf 119852807913544) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121139288) (lf 720652910354235404) (lf 8121139288) (lf 8121139288))) (node (node (lf 972861642219094152) (lf 8265123213309972791320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843405) (lf 8486511192379956658252) (lf 1843405) (lf 1843405)) (node (lf 3326241) (lf 972858889278570516) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 10469212171) (lf 936836688792502304) (lf 9463472261)) (node (lf 88521223381137) (lf 131951865233436) (lf 88521223381137) (lf 88521223381137)) (node (lf 125358017388738) (lf 9150620988537844842550) (lf 125358017388738) (lf 125358017388738)) (node (lf 16577781959) (lf 8486511200076538052698) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187975) (lf 136348770959444) (lf 118759067680816) (lf 1187975)) (node (lf 1368201) (lf 9150503889449974857772) (lf 1368201) (lf 1368201)) (node (lf 13758980237) (lf 1080969471201968192) (lf 13758980237) (lf 13758980237)) (node (lf 9372026984762366017742) (lf 7674539163777948139528) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980732527781374738436) (lf 100065759117336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446929) (lf 1116991671688036404) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972369429) (lf 1008926169741606984) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 108861046964236) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776339) (lf 774704903452196892) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293658) (lf 864791189650931766) (lf 34088820293658) (lf 34088820293658)) (node (lf 140202833862863) (lf 14630469716) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 7305604289999667413014) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 1116991672963498036) (lf 7969786163542802956324) (lf 1237127)) (node (lf 2617548835) (lf 9150611967044938924060) (lf 2617548835) (lf 2617548835)) (node (lf 126457193447558) (lf 981886979388538938) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549855972) (lf 9150666044325327929434) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 2214731789) (lf 1053962168901124186) (lf 111063962566726) (lf 2214731789)) (node (lf 129204227498147) (lf 8265123224305089069100) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 125357211287616) (lf 7449862223) (lf 7449862223)) (node (lf 132507124760752) (lf 122054918258696) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10256632915856673923078) (lf 918817891968155672) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953460881) (lf 1053941275965423668) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 1117018059967332424) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 675621312126959636) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 819740898920677404) (lf 88521223397525) (lf 88521223397525)) (node (lf 96111964126363120197550110) (lf 1053942375476953142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622901280) (lf 1035951066443415636) (lf 53332622901280) (lf 53332622901280)) (node (lf 3211591) (lf 909809593067487254) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3244383) (lf 96767358402586) (lf 548899)) (node (lf 6375596055) (lf 981870486714122268) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1080963973643927606) (lf 13356277955) (lf 13356277955)) (node (lf 7181459523) (lf 125358956118106) (lf 7181459523) (lf 7181459523))) (node (node (lf 1663115) (lf 5637734407) (lf 107763280150566) (lf 1663115)) (node (lf 12148056227) (lf 100067101294636) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 128655343566906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929839) (lf 9150621013826612281444) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 7084252369413516525592) (lf 1071964470836232254) (lf 1204243)) (node (lf 97318390292621) (lf 819754093060210740) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 8855491103254022799424) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929301) (lf 1053925882802634776) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 8634085131775761973300) (lf 29140480991253) (lf 29140480991253)) (node (lf 51683154018330) (lf 119860458373196) (lf 51683154018330) (lf 51683154018330)) (node (lf 3293463) (lf 7969786154746709934100) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 819738704393715736) (lf 7969759139746015428640) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 1008892084881096732) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 9150566945342316298294) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 139653278580836) (lf 15369789637) (lf 15369789637))) (node (node (lf 7526974222789667537028) (lf 1026932874287022156) (lf 882798990016888874) (lf 7526974222789667537028)) (node (lf 10847144907794593103878) (lf 11543314476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 9150620990736868098106) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090831) (lf 9372063010803357253738) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7748434236364146507923) (lf 6715425574329711493144) (lf 8191246189211708604484) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 864790090139303988) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 128649974677576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2089087) (lf 8191075021639542636556) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 8634085116382599184408) (lf 32437673631771) (lf 32437673631771)) (node (lf 531458844581576726) (lf 9150666023434607001652) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1826911) (lf 8486529206778466173004) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8191237155624174780436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 7969876233336327274528) (lf 10000375941)) (node (lf 123708011454621) (lf 8634058096983858167836) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026932878448541828) (lf 9150666024534118629430) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 9371954915616207143002) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 15033491552) (lf 13288128574) (lf 1302667)) (node (lf 1450121) (lf 1035922479140995116) (lf 1450121) (lf 1450121)) (node (lf 13758931085) (lf 112163071557696) (lf 13758931085) (lf 13758931085)) (node (lf 9372026984762097385646) (lf 7969732104954111623176) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339658901) (lf 7084387477402337886232) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161333678096) (lf 8265060178308352278580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547348) (lf 1080983764853276744) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260675) (lf 122055186694156) (lf 3260675) (lf 3260675))) (node (node (lf 8043618172539944263818) (lf 6715425576528734748700) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550815898) (lf 8412580088802280210486) (lf 12550815898) (lf 12550815898)) (node (lf 1144037465621479630) (lf 15704342612) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211583) (lf 91269531746326) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9739988966106397196292) (lf 12214951990) (lf 118758262374436) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1116994970222919738) (lf 48933166964805) (lf 48933166964805)) (node (lf 60480320979018) (lf 8634103170363527299168) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 3288473609) (lf 1117012563684425818) (lf 130855172161606) (lf 3288473609)) (node (lf 129205167022243) (lf 9150566939844758159404) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 136352327729216) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 936823494652968968) (lf 811091) (lf 811091))) (node (node (lf 6715326495144419672198) (lf 1008889885857742872) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 12691900403601361141784) (lf 1117019159478976584) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 693635710636474388) (lf 3162383) (lf 3162383))) (node (node (lf 10537361557) (lf 8043600157037493141532) (lf 10537361557) (lf 10537361557)) (node (lf 1581121) (lf 918834385179476022) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 1035953265466703956) (lf 15101321425) (lf 15101321425)) (node (lf 3342663) (lf 8191246163922941165590) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 108861986488346) (lf 1204357)) (node (lf 14966595743) (lf 1053928081825792028) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 123157516910646) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 136354072559706) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 1105992) (lf 118758396592166) (lf 42334217805837)) (node (lf 11611185285) (lf 8633895976193365557292) (lf 11611185285) (lf 11611185285)) (node (lf 129206375243971) (lf 8412697184591615311930) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574799) (lf 9371999957110039068772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1812127763) (lf 8043483061248158040088) (lf 1071965570347876414) (lf 1812127763)) (node (lf 96768634470540) (lf 8043600170231632674868) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 13690830920) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 82472767504396) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307817394327) (lf 119856968712216) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557064724) (lf 8486529193584326639668) (lf 3557064724) (lf 3557064724)) (node (lf 14698504347) (lf 128656551526476) (lf 14698504347) (lf 14698504347)) (node (lf 3244315) (lf 108861583835156) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 981868290979348504) (lf 107762877497376) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 1080949679992766492) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 8855446061760190873654) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 139653412798566) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 139275) (lf 1117004867103031372) (lf 1071950177185021994) (lf 139275)) (node (lf 12282355879) (lf 1035922479140896812) (lf 12282355879) (lf 12282355879)) (node (lf 43985633099788) (lf 9150666026733141884986) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203907735759) (lf 81372987424776) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801122323) (lf 8486313005409049673752) (lf 7969930297422576746566) (lf 46732801122323)) (node (lf 11745452199) (lf 98961684234292) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 14630469704) (lf 6107603027) (lf 6107603027)) (node (lf 69826908110910) (lf 7305658327697637818380) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 85231410240267290920763402) (lf 9150611964845915668504) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252212596886) (lf 837769591886659638) (lf 135252212596886) (lf 135252212596886)) (node (lf 69825498701903) (lf 9371972922318135263308) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 8191264177221939052564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 1008900883859898412) (lf 8191264183819008819232) (lf 13221666949)) (node (lf 123708011454609) (lf 8486511165991677591580) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151028807) (lf 105565599039546) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 9150612001129799385178) (lf 1892581) (lf 1892581))) (node (node (lf 1433735) (lf 15436177510) (lf 14898937918) (lf 1433735)) (node (lf 58826892337187) (lf 1144008871808499756) (lf 58826892337187) (lf 58826892337187)) (node (lf 5436465223) (lf 12885590080) (lf 5436465223) (lf 5436465223)) (node (lf 7584202832) (lf 7453250292487068925960) (lf 7584202832) (lf 7584202832))) (node (node (lf 702645114753925252) (lf 9371783742546483036184) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953460911) (lf 8855355988668131672116) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 1035951066443415624) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 936825693676224524) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 810733700471226396) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 9371810780636921724982) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621381278) (lf 1008926169741606996) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 10066837526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143287027277830) (lf 102263910105146) (lf 936838887815757860) (lf 9740205143287027277830)) (node (lf 12013887651) (lf 9371999917527620468764) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 9150503897146556252218) (lf 48933166964745) (lf 48933166964745)) (node (lf 495454789460115498) (lf 8634112177562782056544) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 130855440597066) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 8634085127377715462188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 8634058116775067467840) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 7305793433487435923464) (lf 2023651) (lf 2023651))) (node (node (lf 819742003734659206) (lf 1116976278525247512) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (node (lf 16644833497) (lf 1144042956669141064) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 7453205263087864905748) (lf 3293455) (lf 3293455))) (node (node (lf 10805813389) (lf 837755297430192156) (lf 10805813389) (lf 10805813389)) (node (lf 35738289045536) (lf 8412634131997808754742) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025113761) (lf 1144039658134208596) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342667) (lf 8781559988681230073878) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 7453205266386399789082) (lf 548869)) (node (lf 2214846487) (lf 8265006121918684200988) (lf 2214846487) (lf 2214846487)) (node (lf 12953452704) (lf 9371864823832450269238) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976446263456) (lf 1080992560946430036) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 106507) (lf 1080966174479351866) (lf 7969885242734605287460) (lf 106507)) (node (lf 55528894275619) (lf 8043591158634331406380) (lf 55528894275619) (lf 55528894275619)) (node (lf 396360752573218824) (lf 1053944574500307002) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 130857656139946) (lf 9150639026026098540640) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 130856380121176) (lf 10805715081)) (node (lf 24741897609229) (lf 8855464070661142249516) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 9150593972437638709312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 8412634115505134338072) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 8412697181293080428596) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007576) (lf 981896874993287244) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277077) (lf 91269397528596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3219847) (lf 936833390257618970) (lf 1597575)) (node (lf 1318945) (lf 8412634117704157593628) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 136351656640566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442787) (lf 131956428636256) (lf 15772442787) (lf 15772442787))) (node (node (lf 95117487743109) (lf 125353654517832) (lf 7453277332776530870314) (lf 95117487743109)) (node (lf 125906229502117) (lf 9150422824656682041388) (lf 125906229502117) (lf 125906229502117)) (node (lf 8043708269824413548682) (lf 8855446063959214129210) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324271) (lf 9150639029324633423974) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 9150287705672744402968) (lf 999913472794427454) (lf 12013707411)) (node (lf 3288719399) (lf 837768491569725492) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 1117004865827602504) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 119307817394313) (lf 131951596797976) (lf 119307817394313) (lf 119307817394313)) (node (lf 99517749035156) (lf 8634112153373526245428) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843419) (lf 8855419052257054507084) (lf 1843419) (lf 1843419)) (node (lf 3211553) (lf 130851816718356) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 810733703893778460) (lf 122056528871456) (lf 2483200005)) (node (lf 106113677910169) (lf 125354795368476) (lf 106113677910169) (lf 106113677910169)) (node (lf 97926681115943859833552900) (lf 9150611981338590085174) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007367) (lf 139654083887216) (lf 15504007367) (lf 15504007367))) (node (node (lf 647199) (lf 131950724382804) (lf 108863462883376) (lf 647199)) (node (lf 1368229) (lf 112161729380396) (lf 1368229) (lf 1368229)) (node (lf 114912724082829) (lf 981890277923422272) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 675614715057192968) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 7084369463003828371480) (lf 8781650089261079969866) (lf 46732801187861)) (node (lf 62126769446959) (lf 1035926877187407924) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 16107044936) (lf 14698569923) (lf 14698569923)) (node (lf 17114775774) (lf 96766418878476) (lf 17114775774) (lf 17114775774))) (node (node (lf 102815008792731) (lf 6641602571436743295004) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8855274924974350483510) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 9371999943915899535436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 8191327227616722354196) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 918833289358835764) (lf 93469494558756) (lf 319495)) (node (lf 8265006124671624741008) (lf 8486529180390187106332) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 918836583665827898) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974501) (lf 8855491117547673960538) (lf 1974501) (lf 1974501))) (node (node (lf 7600842271574581133446) (lf 17046790270) (lf 118760409858116) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 128654404042796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1144019866924777536) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 111059801817096) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 8855301930079440338968) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 1008905279020630068) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865689) (lf 1035953265466703944) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 7674728317161321299980) (lf 3326217) (lf 3326217))) (node (node (lf 17594132414476) (lf 8855247889082935050268) (lf 17594132414476) (lf 17594132414476)) (node (lf 69823350956079) (lf 1008906378532159542) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332689952801) (lf 1117012562409111636) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293509) (lf 118757322850326) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 7453232287984164061210) (lf 548875)) (node (lf 4228112411) (lf 9371810766343270563868) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1026920777310175286) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 1144046255204073556) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 1116998270033264704) (lf 96768163708966) (lf 1155211)) (node (lf 10773132750418740527108) (lf 7084369473998944649260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 119859250413626) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 9372063005305799114848) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1144050654123114616) (lf 936856480001851454) (lf 14027071633)) (node (lf 24741830492172) (lf 9371999926323713490988) (lf 24741830492172) (lf 24741830492172)) (node (lf 53331750395977) (lf 9371972915721065496640) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8191327221019652587528) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 981868287690965016) (lf 48930482233365) (lf 48930482233365)) (node (lf 12550824099) (lf 9150566944242804670516) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 1080976068271833164) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7231916391796985692180) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 123154362793995) (lf 91270202834976) (lf 1335443)) (node (lf 53328528777241) (lf 9371864809538799108124) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 8486484158687564480566) (lf 46734412128323) (lf 46734412128323)) (node (lf 6778798116) (lf 128658162139236) (lf 6778798116) (lf 6778798116))) (node (node (lf 112711552835717) (lf 136348770959432) (lf 111062083518506) (lf 112711552835717)) (node (lf 1368103) (lf 9371810775139363586092) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8855464078357723643962) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332299202606) (lf 9372063008604333998182) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 774702704428941336) (lf 1071978764487606334) (lf 14161207443)) (node (lf 4228243499) (lf 8412553066105004310580) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 123151745450056) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 991320) (lf 7305631306099873546252) (lf 991320) (lf 991320))) (node (node (lf 972865490711134344) (lf 8412697165899917639704) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 65425170161703) (lf 8855491096656953032756) (lf 65425170161703) (lf 65425170161703)) (node (lf 1843357) (lf 8634085144969901506636) (lf 1843357) (lf 1843357)) (node (lf 3178789) (lf 7453367392674450538516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 10470121500) (lf 972865486348337184) (lf 10000343173)) (node (lf 106113677893785) (lf 136349911810076) (lf 106113677893785) (lf 106113677893785)) (node (lf 112163408068740) (lf 9371981917422762115126) (lf 112163408068740) (lf 112163408068740)) (node (lf 15503777959) (lf 8634085152666482901082) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302673) (lf 14630838362) (lf 130853695766576) (lf 1302673)) (node (lf 11879620745) (lf 11543412780) (lf 11879620745) (lf 11879620745)) (node (lf 14027432133) (lf 1116998268757803072) (lf 14027432133) (lf 14027432133)) (node (lf 9372026984762366017710) (lf 87970057289736) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840614172431630340) (lf 8486322012608304431128) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11215908654132681342992) (lf 1144013269854912564) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1026940568519524424) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 111060070252556) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 8412490002516081475612) (lf 120409073901723) (lf 120409073901723)) (node (lf 32438948806682) (lf 105565330604086) (lf 32438948806682) (lf 32438948806682)) (node (lf 140202833862815) (lf 15033172052) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 87970996813846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 864791193341919286) (lf 107763145932836) (lf 1368199)) (node (lf 2885984291) (lf 9371972895929856196636) (lf 2885984291) (lf 2885984291)) (node (lf 126457663250566) (lf 1026922976333332538) (lf 126457663250566) (lf 126457663250566)) (node (lf 1925227) (lf 9372026973210245202010) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 1080983766665396314) (lf 114362497499206) (lf 3288473613)) (node (lf 129205167038635) (lf 8412697176895033917484) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 126456722931776) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 130851011411976) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 83568521445400) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174817457) (lf 1080962874132299828) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 1144039658134208584) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 7453160227091591118868) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 7527091322972686172188) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608856825886) (lf 1080963973643829302) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332622835744) (lf 1053965465221333076) (lf 53332622835744) (lf 53332622835744)) (node (lf 3227975) (lf 972859988790198294) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7453277323980437848090) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 1008892084880998428) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1116992771199762486) (lf 13624713411) (lf 13624713411)) (node (lf 7181459491) (lf 126458467762266) (lf 7181459491) (lf 7181459491))) (node (node (lf 1155085) (lf 9060384840) (lf 108862791794726) (lf 1155085)) (node (lf 15369281699) (lf 8043600165833586163756) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385788735498) (lf 131953878499386) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 9371981942711529554020) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 702645109585575960) (lf 936857579513495614) (lf 1543675923)) (node (lf 97318390243469) (lf 7527091336166825705524) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 9150666030031676768320) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647))) (node (node (lf 84122774184073) (lf 1080947480969510936) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179428) (lf 8855446060660679245876) (lf 3557179428) (lf 3557179428)) (node (lf 50033282596890) (lf 123158993305676) (lf 50033282596890) (lf 50033282596890)) (node (lf 3326231) (lf 8781442893991406600212) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 837753102903230488) (lf 96767761055776) (lf 1089541)) (node (lf 53330676293657) (lf 1026906483659014172) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 9371927874227233570870) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 128658296356966) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 1080976069815566412) (lf 909820588183765034) (lf 7527046280383705464964)) (node (lf 10847144912193109417990) (lf 981879282807144492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 9371981919621785370682) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090799) (lf 9372063014101892137072) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 810731500642664472) (lf 7969930296323065118788) (lf 1220629)) (node (lf 7449600047) (lf 8043645206227906461748) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 131948912214088) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826975227999) (lf 90169349013516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50031738724379) (lf 8855446045267516456984) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 9372026952319524274228) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 8634103159368411021388) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 8781532965983954173972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 918828891312324652) (lf 8191237162221244547104) (lf 11074117765)) (node (lf 106113677861009) (lf 8855419025868775440412) (lf 106113677861009) (lf 106113677861009)) (node (lf 125358017388676) (lf 9372062982216054931510) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076870067985174806694) (lf 8486529214475047567450) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 15033524320) (lf 13556596798) (lf 1433739)) (node (lf 96768164659336) (lf 1053936877918912556) (lf 96768164659336) (lf 96768164659336)) (node (lf 936861435992506508) (lf 8412634137495366893632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372022478413690945710) (lf 91268592222216) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 837753098406936600) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702701) (lf 8412634130898297126964) (lf 11879702701) (lf 11879702701)) (node (lf 46734747664404) (lf 1117012562409111624) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293443) (lf 130851279847436) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 7084360458003596869660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550750362) (lf 8486367065097252634678) (lf 12550750362) (lf 12550750362)) (node (lf 1008928926708908190) (lf 16107044948) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 7305658333195195957270) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381149601846) (lf 130852890460196) (lf 79791760533807327459983364)) (node (lf 11476983971) (lf 9371981903129110954012) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1144016568389795898) (lf 40136939708425) (lf 40136939708425)) (node (lf 60480320978986) (lf 8855464099248444571744) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 5435957257) (lf 1080987063388209159) (lf 114362765934666) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 9371927868729675431980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 139650862661696) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 972852292208803848) (lf 811059) (lf 811059))) (node (node (lf 711652314142883974) (lf 1026904284635660312) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987383320) (lf 1144040757645852744) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 7453178241490100633620) (lf 3211535) (lf 3211535))) (node (node (lf 10537361549) (lf 8412535038512355262492) (lf 10537361549) (lf 10537361549)) (node (lf 35738356162593) (lf 112162400469046) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321377) (lf 1053967664244621396) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 7674755344256643710998) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 111061009776666) (lf 1335429)) (node (lf 10671579287) (lf 1080949679992668188) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 125356540198966) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 139652607492186) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 1138760) (lf 122056931524646) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 9150404810258172526636) (lf 15369347237) (lf 15369347237)) (node (lf 129207314784459) (lf 8634058113476532584506) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574767) (lf 9150666049822886068324) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5570224147) (lf 8412417942723020161048) (lf 936859778536783934) (lf 5570224147)) (node (lf 95119165653132) (lf 8264961099116549947444) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553901350691461298487312) (lf 1008918473160097864) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783975) (lf 7453160222693544607756) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307280507017) (lf 123155503644696) (lf 119307280507017) (lf 119307280507017)) (node (lf 99517816152213) (lf 8634103146174271488052) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 131955086458956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 111060607123476) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 1008889888475185176) (lf 108862389141536) (lf 4630585349)) (node (lf 87046201075363972919820304) (lf 1116978477548601372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412128261) (lf 9150593966940080570422) (lf 46734412128261) (lf 46734412128261)) (node (lf 65428391780423) (lf 131957099724906) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 139271) (lf 688139) (lf 7969876238833885413418) (lf 139271)) (node (lf 15503646887) (lf 1053936877918814252) (lf 15503646887) (lf 15503646887)) (node (lf 42336164282380) (lf 9372062984415078187066) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203907735727) (lf 666607515802435592) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 29139004497941) (lf 8855247886883911794712) (lf 8191291226307494019142) (lf 29139004497941)) (node (lf 16040452267) (lf 12080185396) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 15033172040) (lf 5704933443) (lf 5704933443)) (node (lf 69826907979838) (lf 7453232280287582666764) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 85232590831888008332066826) (lf 9150620972045170425880) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986125593821334) (lf 102266795671606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701855) (lf 8634112166567665778764) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 8781559987581718446100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 7969930276531855818784) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 8634085118581622439964) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 56630151012419) (lf 8265006138411358617658) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712081639) (lf 9371972930014716657754) (lf 16712081639) (lf 16712081639))) (node (node (lf 1695879) (lf 15704612970) (lf 15972810814) (lf 1695879)) (node (lf 58827831877675) (lf 119858310889516) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1008911876090396736) (lf 6376005711) (lf 6376005711)) (node (lf 7584202800) (lf 96766150443016) (lf 7584202800) (lf 7584202800))) (node (node (lf 810733705035423890) (lf 864774696976515096) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16174686383) (lf 9150503893848021368884) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 1053965465221333064) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 972854491232059404) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 8043591149838238384156) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 918834384642572342) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144036915530023070) (lf 1026940568519524436) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178821) (lf 107762206408726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907717) (lf 12483387450) (lf 972867685371592740) (lf 9731907717)) (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 12482936890) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 8855473106447699329120) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 118761215164496) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 8855446056262632734764) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 8855419045659984740416) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1143997876692123672) (lf 1253401) (lf 1253401)) (node (lf 3959873587) (lf 131953475846196) (lf 3959873587) (lf 3959873587)) (node (lf 15034163352) (lf 1117024657037197384) (lf 15034163352) (lf 15034163352)) (node (lf 3326223) (lf 7674566191972782178324) (lf 3326223) (lf 3326223))) (node (node (lf 10537312397) (lf 9150422815860589019164) (lf 10537312397) (lf 10537312397)) (node (lf 4362469408) (lf 8486421108292781178934) (lf 4362469408) (lf 4362469408)) (node (lf 15101272273) (lf 1053968763756265556) (lf 15101272273) (lf 15101272273)) (node (lf 3211601) (lf 7969930271034297679894) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 90170288537626) (lf 155655)) (node (lf 4228128799) (lf 8412580074508629049372) (lf 4228128799) (lf 4228128799)) (node (lf 12953452704) (lf 12214501430) (lf 12953452704) (lf 12953452704)) (node (lf 1859683) (lf 1117021358502264916) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 1116994970222804999) (lf 7969930278730879074340) (lf 221195)) (node (lf 29140078338053) (lf 8633886968994110799916) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663051) (lf 1080966172667183162) (lf 1663051) (lf 1663051)) (node (lf 130857655943338) (lf 9371999954911015813216) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 130856782774366) (lf 11879456905)) (node (lf 26941055082509) (lf 9150611975841031946284) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 9371954901322555981888) (lf 62127843434573) (lf 62127843434573)) (node (lf 135255098540210) (lf 8191246156226359771144) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48930482233367) (lf 8855355973274968883224) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550856883) (lf 8486484157588052852788) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 1008918473160163404) (lf 1794139) (lf 1794139)) (node (lf 3293461) (lf 7453232284685629177876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 7453376403172240179226) (lf 1204363)) (node (lf 35736342749213) (lf 8486421093999130017820) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 139650191573046) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 136354475212896) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 126452897726536) (lf 7969786166841337839658) (lf 95118293082253)) (node (lf 125905692565637) (lf 9371783753541599313964) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634004080183119200394) (lf 9150593969139103825978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 9371999958209550696550) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 9371648634557661675544) (lf 1071971067906097214) (lf 14161191059)) (node (lf 4228259887) (lf 837768492375031860) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1144026463994478664) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121139288) (lf 7453178237092054122508) (lf 8121139288) (lf 8121139288))) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148048020) (lf 8855473082258443518004) (lf 12148048020) (lf 12148048020)) (node (lf 1794253) (lf 9150566957436944203852) (lf 1794253) (lf 1794253)) (node (lf 3244321) (lf 882786895388983316) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 85771235688476) (lf 882793492458749984) (lf 4630683653)) (node (lf 123705863954585) (lf 126454307012636) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 9371972910223507357750) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577847527) (lf 139654620758136) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 136347495596039) (lf 111062486171696) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 8412634126500250615852) (lf 11879637129) (lf 11879637129)) (node (lf 13758980293) (lf 1026926274868215872) (lf 13758980293) (lf 13758980293)) (node (lf 140203773485231) (lf 84671522357256) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801122309) (lf 819738699897421848) (lf 8191327260602071187536) (lf 46732801122309)) (node (lf 35737416605713) (lf 1053941275965325364) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 16643981384) (lf 14698569875) (lf 14698569875)) (node (lf 17114710238) (lf 7969786150348663422988) (lf 17114710238) (lf 17114710238))) (node (node (lf 102814874558611) (lf 774704902646890524) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 9150422830154240180278) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357932668928030) (lf 9150666036628746534988) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309867) (lf 8781650059574266019860) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 98965106884660) (lf 7969759141945038684196) (lf 581639)) (node (lf 8265006124671490523280) (lf 8634103132980131954716) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 113263053914246) (lf 102260219117626) (lf 113263053914246) (lf 113263053914246)) (node (lf 2040037) (lf 9150639022727563657306) (lf 2040037) (lf 2040037))) (node (node (lf 1187857) (lf 1008926172358901850) (lf 122058944790596) (lf 1187857)) (node (lf 102816082665643) (lf 136350985551916) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 119859653066816) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 114358336749576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84022336846697872777953286) (lf 9150449835259330035736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 1026919677798547508) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 1053967664244621384) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 7453376395475658784780) (lf 3178765) (lf 3178765))) (node (node (lf 15944663597068) (lf 9150395794262824747036) (lf 15944663597068) (lf 15944663597068)) (node (lf 69823350956063) (lf 1026920777310076982) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287299617) (lf 1144034160575987796) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342661) (lf 122055857782806) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3162463) (lf 93468823470106) (lf 286739)) (node (lf 6375596059) (lf 85767544700956) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 1035927976699134006) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1144050653250650196) (lf 7181492323) (lf 7181492323))) (node (node (lf 1269899) (lf 1144019867797536832) (lf 7453277330577507614758) (lf 1269899)) (node (lf 10773348923200854310916) (lf 819749695013699628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 123157785346106) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929895) (lf 8634112179761805312100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 6346382606463792283672) (lf 972885277557686334) (lf 14027202705)) (node (lf 26391299260428) (lf 9150666019036560490540) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843418185) (lf 9150620994035402981440) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 81373255860236) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1026904284635758616) (lf 48929945329673) (lf 48929945329673)) (node (lf 12550824083) (lf 9371927873127721943092) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083914) (lf 1117004865827668044) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227927) (lf 7305703368091958116372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 702645106632753159) (lf 7453232291282698944544) (lf 1597587)) (node (lf 35736342732817) (lf 10469670940) (lf 35736342732817) (lf 35736342732817)) (node (lf 55530505150531) (lf 8634058111277509328950) (lf 55530505150531) (lf 55530505150531)) (node (lf 55531914428452) (lf 131956697071716) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552966797) (lf 13691347020) (lf 114360618450986) (lf 112711552966797)) (node (lf 30239724199971) (lf 918828887084433452) (lf 30239724199971) (lf 30239724199971)) (node (lf 1679437) (lf 9150611983537613340730) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 9150666053121420951658) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013756563) (lf 8264916047727113371672) (lf 7674737355146901635140) (lf 12013756563)) (node (lf 7449468971) (lf 8633913994989921583156) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 125351037141064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130777) (lf 7453205258689818394636) (lf 16712130777) (lf 16712130777))) (node (node (lf 972865490711117960) (lf 9150566928849641881624) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 65424633159703) (lf 9150639001836842729524) (lf 65424633159703) (lf 65424633159703)) (node (lf 1679517) (lf 9150593979034708475980) (lf 1679517) (lf 1679517)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 1026906486007955484) (lf 999887084515213344) (lf 11074084997)) (node (lf 123705863938201) (lf 139648446742556) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026932878448541828) (lf 9150639002936354357302) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526567) (lf 8855446081551400173658) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 14630469643) (lf 909823886718648368) (lf 1433745)) (node (lf 1450149) (lf 1008900880974118956) (lf 1450149) (lf 1450149)) (node (lf 114912724033677) (lf 1144019866924679232) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855513644349823500462) (lf 7453205256490795139080) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190675) (lf 9150404799263056248856) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 918833285667848244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1035947767908483144) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 114358605185036) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 8633850931400998748188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 8043645207327418089526) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612367) (lf 15301640276) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260721) (lf 7453205264187376533526) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 100060390408199) (lf 108862657576996) (lf 1630343)) (node (lf 3422855203) (lf 8634112140179386712092) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177349128326) (lf 1053944574500208698) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 9372063002007264231514) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 5435957261) (lf 1117012562409111559) (lf 118760544075846) (lf 5435957261)) (node (lf 129204361715875) (lf 8486484153190006341676) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448519) (lf 128655746220096) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 882780298319216648) (lf 974931) (lf 974931))) (node (node (lf 100615582834835) (lf 10201137176) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686353) (lf 1116991671688134708) (lf 16174686353) (lf 16174686353)) (node (lf 12691792317210304249880) (lf 1053968763756265544) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293453) (lf 7969669061156398088212) (lf 3293453) (lf 3293453))) (node (node (lf 10805813403) (lf 819740899725983772) (lf 10805813403) (lf 10805813403)) (node (lf 96114251527134608588390430) (lf 1116992771199664182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332220182560) (lf 1117015860944044116) (lf 53332220182560) (lf 53332220182560)) (node (lf 3260743) (lf 7305793441184017317910) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7674638252865355120666) (lf 1106053)) (node (lf 10805829787) (lf 1026906483658915868) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1144014369366638646) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 128657491050586) (lf 15504023779) (lf 15504023779))) (node (node (lf 42334217707533) (lf 5637734411) (lf 111061815083046) (lf 42334217707533)) (node (lf 99517413499043) (lf 8264961094718503436332) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410416455883) (lf 136351925076026) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856897103) (lf 8855491123045232099428) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1812111379) (lf 702645110390882328) (lf 972886377069330494) (lf 1812111379)) (node (lf 792728653582860428) (lf 819754093865517108) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192721) (lf 9372062987713613070400) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114800375) (lf 7674512144379207122956) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307280507029) (lf 1116976278525345816) (lf 119307280507029) (lf 119307280507029)) (node (lf 3557179412) (lf 9150593965840568942644) (lf 3557179412) (lf 3557179412)) (node (lf 14967070923) (lf 125358016593996) (lf 14967070923) (lf 14967070923)) (node (lf 3162395) (lf 9932619796) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 10201653272) (lf 7969786161343779700768) (lf 872488965)) (node (lf 53330676293649) (lf 1035913683047972892) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181701) (lf 8412724203990356328502) (lf 42336097181701) (lf 42336097181701)) (node (lf 125909249589412) (lf 131956831289446) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980976582794) (lf 1080976070084001868) (lf 936842186350641194) (lf 7527046286980976582794)) (node (lf 88859811120685952352403462) (lf 1008900880974020652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150639005135377612858) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 76974940848136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 15944596496403) (lf 98966247473176) (lf 8191291225207982391364) (lf 15944596496403)) (node (lf 11879702699) (lf 9150449850652492824628) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 136347495596104) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826438225983) (lf 7969732107153134878732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 32437673615379) (lf 9150593950447406153752) (lf 32437673615379) (lf 32437673615379)) (node (lf 100617260679318) (lf 9372062981116543303732) (lf 100617260679318) (lf 100617260679318)) (node (lf 69825498701915) (lf 8855464088253328293964) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 7453376406470775062560) (lf 13221601413)) (node (lf 123705863905425) (lf 9150566931048665137180) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 864793387868880954) (lf 1630279) (lf 1630279)) (node (lf 16175128805) (lf 8634103167064992415834) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695883) (lf 15301959780) (lf 13959299134) (lf 1695883)) (node (lf 1400875) (lf 1080958476085788716) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855355995265201438784) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7453232278088559411208) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 102264782405656) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 8486421107193269551156) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216432660) (lf 1144034160575987784) (lf 48384216432660) (lf 48384216432660)) (node (lf 3318163) (lf 882782497342472204) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 810733699665920028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 8633941017687197483062) (lf 102816283967642) (lf 102816283967642)) (node (lf 1144037465621479582) (lf 16643981396) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 7453250300183650320406) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205138888510980100) (lf 1116992772475125814) (lf 882795691482005540) (lf 9740205138888510980100)) (node (lf 12013854883) (lf 8855491083462813499420) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 918836584202731578) (lf 48933703852103) (lf 48933703852103)) (node (lf 60480320782378) (lf 9150612004428334268512) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 3288604689) (lf 1117015860944044039) (lf 118760812511306) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 8412724198492798189612) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 8265123235300205346880) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 999873890375680008) (lf 679987) (lf 679987))) (node (node (lf 819738705199775878) (lf 1035911484024619032) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 103972048137830297449857048) (lf 1080992560946430024) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244303) (lf 87970862596116) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 8633895967397272535068) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362584112) (lf 8043699250522946633782) (lf 4362584112) (lf 4362584112)) (node (lf 123710025179345) (lf 1080989262411497556) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 7969903249436533407766) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 114359544709146) (lf 1597573)) (node (lf 14966579355) (lf 1116978477548503068) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 126456051843126) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 125359358771296) (lf 15772475619) (lf 15772475619))) (node (node (lf 81000833945388945089052676) (lf 123151745351687) (lf 130853024677926) (lf 81000833945388945089052676)) (node (lf 12148056197) (lf 9371765739143089799212) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 8855419042361449857082) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438324327) (lf 9372026978707803340900) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5570256915) (lf 8486204919017992585240) (lf 972888576092618814) (lf 5570256915)) (node (lf 96768634421388) (lf 8412535051706494795828) (lf 96768634421388) (lf 96768634421388)) (node (lf 101553901350691461298454544) (lf 1035940071326974024) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783927) (lf 6272586616372495335436) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148162724) (lf 8855464075059188760628) (lf 12148162724) (lf 12148162724)) (node (lf 122610245001371) (lf 136353133035596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 114359142055956) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1409392645) (lf 1008889888743620632) (lf 111061412429856) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 1144000075715477532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042021381) (lf 8486529194683838267446) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 136355146301546) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 1138772) (lf 7969930282029413957674) (lf 253969)) (node (lf 8486322024707295297670) (lf 1116987273641525292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43985633050636) (lf 918839882200711232) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203773485287) (lf 7453151213295266594824) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46731190542357) (lf 9150395792063801491480) (lf 8191327255104513048646) (lf 46731190542357)) (node (lf 16040452263) (lf 981883680853655604) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 15301640264) (lf 5704933395) (lf 5704933395)) (node (lf 69826371108926) (lf 93467883945996) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 85232590957989897477251082) (lf 9150638986443679940632) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135252212498582) (lf 8264979114614571089974) (lf 135252212498582) (lf 135252212498582)) (node (lf 69825364451407) (lf 9150621000632472748108) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 7969930269934786052116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 1080958477897957420) (lf 8191291205416773091360) (lf 1105927)) (node (lf 8264866511433774596240) (lf 8855446047466539712540) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12027628456416746422278) (lf 8412580091001303466042) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1974503) (lf 8855473103149164445786) (lf 1974503) (lf 1974503))) (node (node (lf 1433759) (lf 16643981319) (lf 108864805060676) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 123156845821996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1026926274868314176) (lf 7449747535) (lf 7449747535)) (node (lf 62129789599792) (lf 9127313416) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953460909) (lf 9371864822732938641460) (lf 12953460909) (lf 12953460909)) (node (lf 53332287332377) (lf 1080987063388209224) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 1071933684510605324) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956091) (lf 100061195862070) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1035947767908483156) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778629) (lf 981886982677020730) (lf 1071946878650138660) (lf 10268778629)) (node (lf 8338730055520019054755) (lf 9372062967922403770396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1008908577555513402) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 9150621011627589025888) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 122059750096976) (lf 10805715085)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9150566950839874437184) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 7969876220142187741192) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 918817892505059352) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (node (lf 136354476007576) (lf 1144046255204073544) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178773) (lf 7969714097152671875092) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 864776895194464284) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953452704) (lf 8633995060882726027318) (lf 12953452704) (lf 12953452704)) (node (lf 15101272225) (lf 1080990361923141716) (lf 15101272225) (lf 15101272225)) (node (lf 3244369) (lf 87971265249306) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p37387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43d2879f242a423c0df8113022e0c9c0358f9d207e065407b83f5047a05cc06382210b6a43e290ac0fd03b2485417f87c1104a1f2c193903f250703dc1fa834ca4a701ac0cc821902f1423e044820d078a4ad40dd479981121ea43d2881d104a1f143cc92829fb3494c171478fa1aa4b0480a908f214a3f64043820d078a046c032833104e20eac3c782e4a583425c856901d04e2022419383c505ca1f0c41087b700ca0c9c95791e0a30b17ec8c252bf8c06098295bc087256d4af639985d2a40b48140b685bf0f261f641f84f6d810e07640fb81bb022e3db295dc6030a694ae637d86888f1f1e3c3e1446f80de11ba3c7c8210f1e05b295bc1c3256b1e7417252b38436176a92bc6b10e8d1e7692b879ca563043429847d9902a1f62938c33100ca083493891e10f6e20843ea52afa12e4ab61d58fe08ff71f6c3fd479790461e5a927c08501da0c1c020809c8f77005492787baa55704540bf8166826705bc0995233a4660b928b2c05122c94aa638986f8a54f0cf436a458d8b1a1be2952c30701da477a159c06505651de63bc80c6a547043c27780e4a54313c4072529fa432028294ec35b01c94a6e1ae80e48f0b20743c252998db2146a94bc3f504714a563f4875aa5270bfc1a65203a406031a948c32b23c14a3e3f587f7904a1fda946c091066e0392254c09309514a2e1b480e4a513042c12f44ad812612b2943c47f0a314a1627f85dca5070b9400781baa50300dc050527fa4561f0a93dc4d900c2103c93d527d80c249ee23c84608efb1df4063527980c206140b4527787b608e293ad22b0ffd49ce3b980c6a3c7478c159526f80c249ba938c3c507d501ee030807aa4df00ec03951ff80c247fa936c3f506a5483e2f2851ea3df018490788150f760ac4007800323dd483e03087630f26483a901d20305690fbe39b83ee8faf20743eb51f5802a031c8fa874ca4d720543e3526982424992933c0e30a694996035822102e91f8641087e08fe71f6c3f95219a432031a931c775018d47de1e280c723ee06ea930d22d0471497e03080e9013a01d492ed22b0ed50b7e1e282dea4b7022416f525987be0fda92bc81d0f89495640187db0ee1494e04e92518f8e20543b75223811a040418a92228eb31d64401524f902a1d52926c53b0aca154a3bdc77b018d492e1bb8396a493197c36a519f8f7e467c1a6524785820ee2922c2cf0801490e1be83e90795480607f92008f031e04412875ca4830ddc1e5523f8a761be291ec4f301c948ee27f85d8a47303f490a51d9819a034c8ec523786ee0e5291ac2e12467031c8fa87c0a463208c3df522f90421eda916c7a7245720843af522780ca489a902c063018e48140b652298c0609928ccc04d2331489e01c80728ed320943b451dda3ba0d3a912c10324470154058522181120194138921105c21ed490fc8250f81480e90187b6a43b0194908521b84060774063809f24331dcc4118766a42f03b4183834ea42b023402580b08eb3031c3ac877c8eef1ddc0635213818e11843bb87ed90421fb2908c2710565483e039800102cd0d461a880c6a41b02741a68769104a1f2a905c093241313b407247d18fa2031a903c8210f1d48163c7920390421dda3e8c779232a059a1a8c77b06a21d5e3ab87d0a40302340fb91d88f17208c3c551ff80e6476e06391db0eb547f640e879ca3f7082c0b347b390461eca8fcc8250f311fa641187e8a3ef1e648fac8250ee947ce3d1823a83a7023c0e94751818e1ddc3a8878f02d147c609081728f231e4440e87b8a3df059c03991ed8f16208c3ad51eb8f4a47a64128780a317024c8c551e78eae1eea8f2c60b0ce5478e3dd80c70eae1dea0ebc08f03ad478613882b083af04a40eb51df869a477606387c923b7208c3b951d980a602c28ebc70b0e754756388873aa3a70a841cf51d1811e075a8e7c70b0e51473635b8742a397159c393427984ee09e438351c986d6101a8e3c22d0bd547163868726a38706d40f151c18e161cf28dfc10d04c546f61bf83a0a377038c2ed51b98e361cc28dbc7130e7946d60a991b387020e828d8c23307f146be38b8742a35b0f4c1ea838d05ed46ae016802f0c4d46a613e833d05ed150e19d82f68a6f14ec2a18441002a1f74411874a8a5b14b40688536a34f1c4c1f183b0a34b006c017844ca34716ac2008260a2c7106c8b151a1812613d420d84aca33f208c3e4519d819a03442ea519b81a2038412f446780de119a8ccc069020a067c04151978fde465640e8790a32711a4322864b0e0d46461c0839ea31f035c06e8032a31b01bc27a8466a31713dc256517780d204348bb5189820a08640cc825ca30f049c2a4518589e2460e10d85d4a303136428e517f8b6e17b28bec1050432066412f517b820a45e60349177834a020a407c823101d45d60c982678242056a130c267019a09828b9ce771cf245c638b8730a2df17ec8b6c4f10a6945ae0858370852f053c14b8032a2d30ce43695163812613d425245d7812610548b145d38bae03842e9516789de14d28b2c0690212020a8b1c4c109da12928b0c4ef08cd1cae387856b0e55457e246858ea2bb09d417a515b891a19da8acc48d0b2904c609881d0a2af1c3c39551558e561bc41ca515386921b828a8c37d07b60f228a7c27506760afa8a6c3490611452e28785131b5d) (ReplayFast.packedGroup 6 0x48ac03d51a9a45601ca8d1c20303b600e4171519f8f16208a8c9c103099e02d28c6c41308a145be136803b05c249fc0395161808209b404e925105c108f6044830104da08f28aec419082e1c1a8a7c5ab04c5433e1ba83948f630a343d887c2a02b077c80a500981da01041839008a18f043429750a5886a423e28784b8a0af04840ba50318a76409e21985508fa70b9490f87d2a02b045c79e40c7a12e031c1d49027219e405485283bf865a0f1413882e50f8648bc15843b7876e1bfc1df5027a04e42b2817c2ff095e02d2813d097064a031c1d482710f961ed490f82e5258a4352808c215240908f6191823ca01b0cb490a5009810a4832802c08525493f66042929e9f6f01948f14f8980ca480a7c3c0eb243514de2a085369eeb01bc8c9429782aa0a5a79ec32d211d0b7e04482de9e5f03d49434f2789ba483a76dc32724d93b5e042925e9d9316bc8d14ebf840a4aaa412c06f2545208e10292789043136c93e481f810a4a0240ec32b244101de030807680e70184039407980c201e203ac06100e906ee04381ba8563019415840a1810a0282051c08501450b8604482e0837b021c0de41c3810e070a230c06708c10276042809c8927022c249445f80ce117a232c06708c9118e0338462837f021c0df42b780ca0ada15ac065056905b6031816c82d3018c0b4416b80c605aa0b3c06302cd12460458490813f021404f48198a2212e2172c08905c9125604584948383021c0e0474f90421d3a404c82110111ec641087b08f0720843c14817904649ca3a5c8230e95205641188188feb208c3fa47db8fb6205a406c7db1019200e3ed88028fcf1f6c3f3480b902a207a3efc81d10151ea640e87a88e9b20943a647af904a1f7a3aac8250f5d00563aa80148ea71d4c00a474f8e9e00523a6c74d00291d2e3a5801485c703c403082e29d730f14106832d07d51f2e03292908f8f046c03191fa8f83080c80447b7812246a22a1c0910a851e7603791608f1f04248b34775821a45ba252c093094902e604680b8816b023405a44a78126129a255c09309550afe03682be85fb024417e42f581220bd217bc09105ed0be604882f88ee702448ae42fb81220bea0b9c06b02e505ee035817a810701a404140b3811a02ca058c08d016102de04680b682eb01ac0ba4131811e04c20e8c08f03a1073e04781ce83ab023c0ea446b80de11aa236c06f08d91d7e20d918c8d2f01448bd446980da453a063c0c721a908f68cf82e082ef1c5437c40c78f1e08f434b80c7218d04de0c8823a818f0c9c0638137201a3c9c8089005010a0c0c13892b4826f083409b806502ee3b6c7a0903101e600dc1fa81dd0ee63e2417183ad82fa3b3a171d26100e505de193806b04e20eb47978176826f021c193908b1dae40bc79e83c501e6077401b83031fb1031e856902904320c9c0358089018e3dd48068ec91e4e00e4032827101e60c0c17087c30f821f1c4108825102a1d7c3db87cb0ede4b048f0834d013a05f409b83e102e600bc81340c7811240a410c832700d608341e282e304e20b943e18821018e05cc0be92c2818f0c9c04483c504e20b943e088250eea1f0c41087b70e9e0194106802f0226423c3ce80f3018e484426b86391d72077c01c801508ba11a47b34eb98c72135c78a8037002a11742348fb68f3b3afc0ef8eb885c7022479e8f870606045c0ef82e30f3a06ea814c21900d6064c8f846978d2e431a804c087022e076c0dd46978d2e42b27bdc62300653b3e09087bf80d605da3b9c0f30316076c93092268d2f08f43c792c70ee6425c80e83ad84e201940be8089064e01ac10683c51d9e0b943e187c1104220943db87750f4a1f2c3e987bf032e43dc81f8ee501e20fd411f926d24e2484406383ed0bc60eb434b87388f7f0f14106806502fa02241938ebf1ef603cc1fa823f24da031c938921107da0eb434b87998b761ce23b9c06b0f32415c76490050ee64b247ba477387ea081c079827100ca0224193808d0316489c3ad875f104620843b987bf0f4e1f3406382e1047e08e493682ff0602142c0ec9009244a40a282bc06b1d9e4b249294ecf864e022413883c505ca1f0441287750f8620843db875f0e9e08340328117211e076c76780f30072031c908801500ee135c31c840908b211a482b5253864e022413883c505ca1f0441287d30f961dd43e188210f6e0834032806b1d7e3dec07983f5018e484493683ed09ae18e436b86970e663ef436980cf01be494c0b94799864e01ac76b900d205e03cc10683c507ea1e647c392c9824205da3ccc18b03b61e6411c52c781120c9c11e878f212e09c4949817d03264b0c41087c305ca4b161e2901ca5871d7c7728f9d258303cc913502784e2019404487c30f822084412874f0ebe1edc3ba801500ee484406384590c72135c2349026a50703fc046908f03b24a0a949c21902f301ac0bc5283816616ac12f52538226006c1e28089064e0234172908f0f82076441280b10f964a4a11ed0c70f1e425c8568327011209c4929823d25063c9c8028303256b0b843e088250f9616d2941c271064e3d3481f80ed0606077490a4f2f822604848478f2f03ba076c78a4f2f9e5e077c7bd521581120f1417287c7102a1dbc8478001013916d61939282847b4074138808900ca0c9c10683c505ca1f043e38825102a)) (q (ReplayFast.packedGroup 6 0x420c82d416d82ca4ba4001909725ee047c3e581bf04423ea40b6818504423f823e9c6251ef506fe0be905709e24ba419582711f520f1417287c523fa1f5c0b68191030a3fdc2fb87d30e660fb411581bf1e7b161c2ea47d38bee0efe27885da82db09c419583c505ca1f143eb8fcf023606241d592b720b20fc42c385f72579047e3e5832b00ca02240be92e9023e05b40908221077e447489084dd0ef6479c97943bf82fa4bc41df416d8f96047c07092e9065609c40328fa9078a405417287c3245e05b40c28ff509b63fc4195921d0c7211b20b6c27106560f1417287c3240e3f3c08d83ab02d9047e0be905725d20cac138806501123ea41e29015023e43ec08d818507564adc808905a823f09c41958fa9078a0b943e291fd25d2019480a85b30fa63eec1158f3d037e047c2c74fbb84e20cac1e282e50f8a1f5c26b8fcf02360eac95b83f10b0e1ccc2ee4fa9a09206147f547d3865609c403283c5202a0b9426b87c50fae3ae41f683ab0e663f3c0c88ff70be2176a3e5cf9d031640fa0b2d01d018e000c84b92f702ca1f4c3e58fa90402086410d90d5065609c40328089078a4abc87c8fbd1fc13ea6085827102fa097413281d903ee180c2fd8fa91fc240a41d490d50b7e3d3419c86e7201a0bfc1b845bf865609c403283c5041a405417287c30f8a48bc8fe87d7056e06fc1f885bf0d4e45127d4c11b03123eea3e5c0c70006425c97b87cb02c93db60fc825c8f97042c3e98f6d0402086410d87cb21a93db60be825d03b243541388f3d0226046c0ba8fe08f970cac1388065078a405417287c3245e1f2c87d47d3865609c43e990d4862b48040fb8053062a4b5a0b2d1ef043245bc885810b065609c4032817d21aa0f14106901505ca135c3e291fd07d63ea47b6816487d709c41f581649f7b046c8404fa9821605f406f833904ba09940ec86030bf63ea408b818f1f773cf488f4fa99f523ef47dd820d09d640528f7d16f1fc1442e13890d502ca4354085817d07d647bc06f910aa3df05f486a83eb04e2042c12e81d925dd0fae138832b078a0b943e287d7041a0fcc1f583a9255a3e7410c8173022e006c941516f83023e72885c32b04e201940be83c5041a405417284d70f861f1491791fd0f963db410c821b21f73fd426e8ff89edb023412e80e500d63db23e5c3ab0f95420e08d83ab2103404495b47d3878a1f4c96e441d883e1074383507981120cb48fb501581120cb41e292328007000c8564fd189a207ec0594003800640727acc3ab022a1f2c3c881668007000c97b80e91e9a3d6400192f701e2425c060903f04e2480417f82e10f8648bc3e583a920523d9e95790d49eb3000c97b80f50176030484b90f51f3a045c01c90d504e201941e282e50f8648ac917874f00f2487420484590c723d648754f63803605d27acc4ef08dd18463eb8eb88a831aec3a045058a76163a001c003215911761bf839e8823137c26d90fb21d6192423741b389ba205a001d01d25ee425c06380030202042c0d990d4878f00dc23f84b700ea06de92e809e83674ba41958271078a11741724165a02a3d32001d2f7212e0cac138808900ca031c7e881650006083497483c71eb200dc039875b0eba1ecc918876923d21f2c17282e1075206cc0db83052052027c3a590791f5212bc204814b085a442c02e863508a50f1e10692e9065609c48b792011f5200e41e380728007031c84b92f71fa20cac138808900ca000c22e82e5078a3d6401b80730eb61d743b087b3102e1da48f487a90f96487426b83a908223ea4814904903ba027c11d84af0bbe141488e86e90a6510463cb841088bb0cac04480650f86487c915922f24c601cc03d921d09ae00f401b845b0c723d8c9068f668007031c84b92f7000643521e3c75b0f6648c43e5921d05ca1c541e383b280070cac138808900ca0f1400182e503b21f0c90f9223245648bc931926f00e601ec90e84d7007a116c31c9081241a420a208c11703be1d2c0de809f0296184422e8541085a104280ad0151f393f46195827123de3fac1e2800305ca07643e1922b24de01cc7e8803725f147be19592eb23de0eac86a52f9a4463c728b7c2ff062a45bc83c52f7818e0b4c77251f38f1647ca97ac6b10d0d4bce3e592f187521efa977cf3d022e3e72976c35f24714bae106820b1fd54ba6106820320914b9e304862ea5cb03a401b8072a5c70cbc3bb52e181c614ba96fc5fb04c54b761f98eb9075240a49574003a5ba1d6c039800100063cf296ec3c5065a1e5c91892db001e0b9296dc3c5041a06ea96cc38707ad4b5e0ad8163024a0e7a96ac6d30da24b4e30f8688a5a3179c28c52cf8816117a966c6b301c94b2e090817aa59305d4963c02f08cd4b1611d809f0ed21e92961d15d08a14ad627d846ea55713ec23652a58c321a22951c7830ed548b6916823aa53f18d48c65291882613ec23352878f2e06f28b0c30522c14a062779252a33f467c3ad527f896e027a93ec5ab089949e63ad878b23f549ce2f3823aa4e305a48ca8752a4db13bc297526186ee0f2292fc10303fa134405952538826119a913c37d0795489640b91f2a443153c0a5521ba40e05a290ac7850ea54846928809ca41f48ac03b520d882611ba902c40b08c1480e0908172a3f7082c08d8168a3e300b409583a10555478e31a8450a3c3) (q (ReplayFast.packedGroup 6 0x21562d288d08b13024c04892b88583000c2d6900710c6214c2d5808d011e22ec04d85a511e606d47904003a00e000c431887306fa232c160885526d62174482890911fa035c06485350122162428988ac90bf1c5430786f890bb024c04886890c0e187c37c87151205216e38e91cc90b31c243a148558a76169c479483986fa0fa499a42c1a00e000c1604643860e3cfa2c4c2dd215d0b0645d88cb11fa035c064802b0032404c456400380060b0446a88bf0c86162429d85a911a1190e2af934510711626046808f0bd608940ff81350aa50b0642680030582035c069808f11a2175481142c1811a00ac00c8857117e22742d388af013610cc2268f488007035c064808d0056006400185a910ae235442688bf0b4e113429788af113a026c219850d1ec9000e9c082c10b1223449bb8093011e0244001858b011a3c842d9802b0032215c46a884d11ba026c2db92a5115e2394228874126f613522c4c8d110ae024404782dd109a06d480742c1a6ee21cc9a080d7019202442d785890cd214cc160864310b223a447688b105ba1444857464381ae032429980930c86216c42f88550a22123487a464386fa024c04882dd215a0b742c583cc8583024c0468091011e217447580030b160b022c4d37710e6024c048808f0cda4a9434386890006190c2c448db8a1e1b6a2c4c37d11a2236c46b85890e2a4bba9c0c71711a223542db88e4a6ff103c8fa5023836a408a9bec5130db54dee06b80c926f31b8c29a537781aa00a433082bea6eb14442f450138a5e1134286843321c5401e9b388729f9309640d442c186fa403c7908fc906060c14809900707960eac160900aa6e7096420352f787d24bda9b8c43b0c554dbe21d8550a6db17543a3536b86da10027b8cf771ee20774787536982820e5a9afc13526bd4d9e3878728a6cb0dd41cb5363851248da9b0c5a504bd4d7e2ae9080a6bb123433950b58abe4cea845c145072d3f5e16e848d216a3f5c1d5908aa6b7182c16e9359891a19e29abc53b0abe4d560a08552a6a702340138019011e057c0ff5351850248da9a7c08d01220c72447c1b5203121e616e83cc90db223c43c83df10d9223e1ed83e9111d4006048808d20014d2e1be934aa0030d7c18d4f798c1618b2791c29906393c467888f229e5714ec2db915e9e233c447bc81df1e553c8e7919000a69b02340478fff1e4207847b8534b836a0f2a9a4c5b70b214d1e01b807524ba207a9a2c24d08054d0e1ed83f8a683009c069817aa67f15748ab533d8aba4cee29d85529ee71ac43754f239ee607847914f1183b60774788487f8b6e21fa8f6d1ed02cd4ce602b80b4a66f1a7c8ea533585ba0f2213dc27b04fa1c1a3a5c06504d61d2a999c63f08c94cc604584e3102d4cbe19882150eed4cb60aa83a6a6574cac2f085e720a94cae89c85e520a54ca6080831301694c9e33682f6a64b042c991c21b01c94c86872847f21f94c7e7cf847f1f314c7627e846ca6370cdc188931984e60bd298bc04f01054c5621c8630916714ec2c848a38c1618ba448c8a3112210e445948a3887610cc4514f13896612c4789531386920fda2dfc5bf08bd4c46180925aa61f00dc259809ea61b162c24846538ca60afa985c53b22bd4c268d4876aa60f497404e5221808e4882982c0f300e54c0e2a7856e8f0312042a780750f02052a3a8c0630ea14c06136830524b54bfe36c8352a5fb0874094817aa56f13d495b52fb8cea4be616b83d0a5ef0b7434890baa5e707e420152f1870e0f42977c6090df14bb6304862ca5d70d7c20352e982a60e8296fc299073d073e3948cb282c7048c0e7415d82c6006c0ae52dd8d221cea95ec4ff0da54ade20d846e88ab156c2ab444b8896007c22a52af8a261b82956c41508994a863818636a51716dc2f5528387020f5a919c2a1074548a62ae8726a3ef0a841d351ef86ea0f8c1d9516f86fe0e8a8a2c2ed07ad44863488676a23f1864341511d84a6100a885c373072d43ee2db8592a1ab1c2c393508386da101a840c55320b71bbc3935059846a17ba824c6ed0c55186e30e861b006540fe1ac928aa0531af4072501d86920c2a80ac14503cd40461768684a01b0bb41e84ffb86ce1baa7fcc37707993fde13982f69feb022c0448fbc9fe31c243934feb86be10027f0c51109753f3e11981e49f7b182c33c47f18a761652005c0650fe21fb48f3877700160aca7ddc08b09ca205a7d4c05701653e762d584a89ef7043496f4f1d8ed21faa412c21b021a4a823e5c1e101391f1630f868288c300f423a84610b7f4a5403a459d809602ca1f5c21d0252073a15bc59d026106fe0978381039d047e1fa820705c5031e10883ab02cd000e8568003018e425c08f80e725ee03c407a80e9207e43d480e817d037e0c547a641bf82fa47bc10c90d5037e0fac91441bf9f3a063c87b416da5da46220b2c4fd0849047e80e80c70006425c97b816502da43540be811f0f9606fc0708223024216fc97492f1056d16fe195827120920f1417287c3245e4bca0dfc17d20ae06fa15bc32b04e20f1417287c30f8a48bc3eb82b71d720fc431c822b0e6616fc3739168837f4ba4087832b04e201947d483c5202a0b9426b926b0ede06fc0c28ff909d6139c7fd8ff106721b9c412808d0a623c74257803703ba027a0dfc3c5065609c403280891f9e) (ReplayFast.packedGroup 6 0x2e005847908ea23340be806f00d64a8c7ee88a727a9002e23c847511a6139c46693e501ba032c037806d00d2017ca0282132546424c4708535274e1ba443e90c30c7e03cc00593ee91c3156441b85790e5a2382a03c5c30fb61e52a02c06b1fb920ae23c8475119a4f9406e80cb00de01ac9518fdd105614bc0c294038c0640ea415c47908ea233446980dd019601bc036806b25463f74849853110561ba486147598eb21472a00c26b05614fce16e9150a7d71a541f191d4a7d3133429753d99d764fac7cd48e78f2a1f6c2e348cda7ca234c0378025002e11342d584cd0b4e131c9ec93f3119a3e6c87690eb20364fa42c581a111ce179481e53f380d2009400b844d0b4e4f6426384cd0b563b9c75d8ee51d8e4fa42c581a111ce179476648cd804a005c22685a727b2131c26688d308f243d480f858b11994f9606e80cb004a005c89993f3280213349f2540180de01a49ff8ee30902437a9ffc47b08e63b829f9d13300de01a477490ef27e64ff623a90e4a7ef08cc2f7482b89ce017c109882b27df03cc19288170ea21d6c0008072a26701bc9fb913308f644e623c90fca26743bc780c48321d9234e46993ef1e0244cc23c847508f649f489c85f322694fee144839aa267234c9f78f0100de44cc9fd8481090649f489753fb80de44ec23f927d22614fe6195921ca7cb4f9429851339e02234c9f785f300de44fc240848322664fcc89e4f01a7de234c03780691e024fe47828f0308fa49f477d53f980d24fe4784847124fa3bfa9fcc06908ee11cc93e8efca7d3009400b93e8a4fb009400b927ca7ef01bc0348ee31dd211dc7734f0191a64fbc2f98f00a7eb1afc3a14f0180de01a47868f0708ee11cc7858f0127e7009400b84cd08994fbe9f780691dd617c446953f180d201bc77153ef91a617c49f753e9a7d211329f7c06f21e211e42fe90fea7db158439653df8de20e5a469d3df11a54fae23c8f9e875f0ebc39353df8bbe4f7a9f4c021002e16bc0ad4f87810e3e1a9efc8b511224f7c2f453e79fba4f560c2903aa77b12bc037806d00d6017c23a803d212a3f7c81e90c5066603c410280730eb61d743b18fbb0ed21d5c8758353098a08cc04f8f4aa54743b48f1c47521c50036012801723c5002e005800d08c9400e984809e916b2244289850d120e4f542bd88b49e5b07849514f259e4a400c0ef8f2c9e4b07840ed8f24916b11fc24180dd01b201bc9de91310baa169c0128017116a4f96332844ea7c7169c9ec53e1893a1a0a9eac89127aa4f7e2b388e0a7ab241c034806f112215ec78249078a26224423b93d50e5a241a9eec26b27454f5644893d500d211c423c84770af63bfa9edc40f09214f6606c80210b5e07429ebc53b0aa14f56012801727a7199422853d1851218c29e2c0d9019605f413293b2a547027c951814a905301a4042808b10523adc2648ee4912b20ac3a846e586660c9477686e51db92246448889b00de01a40128017278a3b8c44a93c0a78b01a4012801708f211c49e253cfa7823b8a9e6c37510bd4f2e01e807508861ebc3ae53c98872155a9e3d245074d4f1644a8ee0a78701a477053b380d601a49d953c188f211fc86f53bf8eb61fa422f4f1d9e3a027a9dec06f00d23c3423c913e88c3102c23053bb8e224ee634a8738a76f3ba40c38ec2a7674ec49d98ebb00d601a49dac17f1d854ece03593b100d23b329d8d3b1030a062c7b453b19eee06047e653af83023f8a47fc1852089229e06580dd0a6a14bc3748ec89123224406e80d900da176c84e8891114e036406e85db00de43fc9d388c1a1e218fc88348a79122037406c85db01ba032c012801721fe14d432e8663114e230447f84510872439a8dbc3e3236d4eb62d7844ca75701bc03580691fbe3b8c0c2903ca7530a94950d2a1073d20f62f4883c91231c5c9d480dd01b217540658025002e19a429a8891112b199c228489180d23b9c03790ed21c611d444a86670b4e22429d4c74121fe4e9e06e80cb26f14e963b087ef08f2117c002807480170c9400553a3864a3eda9d0c38707a54e7e10e939d833a05d29cdc40b08e6117a9ccc26b272f0ccc159520f8a32483c3ff5395809603f4041539389b212c4248844127231f843fc538f89fa11ba9c6c61f0d154e2e2649389882a12929c3c71f0e854e1619480ed0eed070e2c581c2a707108c3834193832605d29c0c59f22c54dee096817a8cfb13e433e8423094d4d369a685a51c314d3637787090e1a38dc3a287430b661afc9a653778b5a07429a6ce3d22be4bbe2d58d9c927316bc525486790ce24e448e8141146924e609e8145131d219e49c89df027e2d9a422c867108a05044244867827e04f443352d3836a164295cc09b03d1473635b90ad8e3a1d02811c4392027182c315500f8dde154a803c71f0e893d9621a862a9e7f23a437986728a9b1bcc2a6862e91db182431548eb813612fa474c5b70b1d2396347860f0ce523761f183f891a3015c05c48b18126024496948af88020d0436e487da1d23bb423a90f290e73b5484984752129217684490970ce2427a42ac8550005215e0468091054a0c7242ac08d01220d7c14c8316909b0a641d342c18b6617b2001c87d00060b0442b85ad109a16b442a81b510ba1cc42c4887305ba2372439c091011e403a42ec027003215e40ad85ff2699)))) (q (q (ReplayFast.packedGroup 6 0x3607b87508017002c034805f001a005c0c081831dd1005e006802100d601a4761847b1fc90036005813500be4ecc034802100d60034761847508f23f7403693ae801b002c02f8181001a01a4005813500be4ecc0be8021278611c47738603114d003602f800b026a003493e93c4801b009400b800d01961132006c05f001604d49d9800d04a604d41d388448197017c0058135276605f406c80cb0b5e097a036c0dd01963afa02fc021001601ac03486ab1d8604541578ee709b60ebc109874b1dba171c413881500d21aac005806b1d8604541578ee7004211c477086e50f1a01b476a805f001a3b44135874d081e131c772482780d21aac1578ee7004211c47f78ee0902b1aac0348021055e3b9c2388ee1105212bc7f7474b80d201ac761806d1daa0c9407d8894875f1d2c355806900420abc77391330ab201b40358eeb0bf2241c1d783b710e90ebe44888f900d201ac761806d075e3b52372c6ab00d2002c0358ec3022a01b476a80c71dbd171e02282cf1da10abe034806b0d563b0c0368ed50042002c09a881527fe3b84774840b055e1e548ca87f3106e069c7668827040a1b942ef85f70b8e3baa372c06900d63b0c102802100da3b5406e80cb00de017c29a93a70dca1ba443e8edd09d203dc3bc4837804201a4770840b27fe3ba40368ed500de180c9d3887d09d24cca157c0690d56008440a93ff1dd2037406588370c0614bc03486ab09a23adc26182ae906f01a4355800b00d63b0c08a8ecd040a05a2157c02100d21aac77284e1011612bc00588151dc2011c20593ff1dd201ac761811500da3b5406e80cb00be0abc41b8ecd0c0614d437286e927c63b7476380ed0416498a40ac4cd102920de042806d00d23b5406d805f00461fdc3b4874d24be124c1358ed90cda3b4417b82ff062202840768edc855f00fc0428115040a3cb4075876b0ece481c3a78817055e059a40ac00b026a0374065806b00d214bc3a586031fe51d2e034806b001604d40d388368d571aac07880f301d2008423c874b21923d147b090348e971aac07880e9004211d423d80dd01961d2c37485310a6a2054267940321c9205679486031ea11d2e35580e9004211e403792a31e9e009400b84d308991aae005803900e61aac40a874b004a005c263844c8e97002c010847900d63f8c08a806d21321d6c01c90f50116103c3a5800d20e12056355881501ba032c41e8ebf8c064fa241ec069001604d40358ff2902b1d6c3c5875d001600e4010847b026a01b4035806900be069c4139045107a410c7f2909b1faa3afc102811521ee13842078814a08b002c035875b0f16008423c90411fc63c6e1028849822a05a240ac8150e9920f6034800b026a01ac0d3875d0ed2008423c803908f6037406585fd0a5e12bc2678f1b109216cc41e4f1b9f9a3cb478d484980161d6c3c5811510924114854c21302d121260058115233d205615788168d571d6c3c5802108f211d423d800b00d643948718fdd022a1aac301882320751aae010847500da424c23c90e30ec61d5c3ad88150f66037406d80cb00de01a40118535274e1b5c374887d218613a431f8329069e487435582ff264e42a2010c00b01ba032c037806d00d64fc401090951fbe06048a7922d278243b4301852f0a6a4e9c36b86e921e6431419480f325821d8c3ab835307e62122916c021229e17fc8a78025002e1144333857aa29f4fc4005806b00de3f7c0c08069026a3fce0d588369fdf009400b844c9fab009400b8fcb898211327b0c0cb002e3f4279dc307013922d61098166909f0d241fe484981b2032c2d7914e804301bc81e802127e203c4005803900de01ac42488b5109e3f7a45ac5df11693c9610282e2909321249ea40218016076479281e100de3d2c06c802103a2032c00b85a701653c960ed806f2035213e102922c90932124102806b00de08247f982031f9617cc06e80cb27c614ba424d3f10016062c01c80dd01b2032c0378021258a14bc29a84af1e763f542d785a7099a074479288491ec210e4332884e9ec301bc0358f611fde3cb408a876b2212481c0634fd581ba032c268852e9e770374065852f27e201bc005806d1faa134479d4fd580d601bc0368fd5022a0374065852f095e00e4796876b240e208a962d3f10016062c0788039258a46a43d352c58bbe4fc4005818b01e208ec06c81d9004201bc00592c51e4a16940e852c583b2032c00b85ab016522d62f288b49e5b0784796525f811209c43a64f2d81d6027a469c5af0a5d233601f81df029520b63c1879a9057078496247db807e03ac796400b81ba1f6c065882d0a6a002c46688d300de01b4035806900be005c75d8ee31daa3b0c77084e70426102c9d386e910fa3b7431f84650fe620ac92f8eb6905b002c466806f00d23b8c77084711dcd20ae042832501da1df23edc00b119a4f9403780691dc63b8423885fd1dcd171e034806f1dc6139c06e80db0fe61f6c23285c70c7218fc3998eed0dc61b4a005c06f00da002c84a93e527de17f49f7882b00164f940378f9b207a0684453482b81ba4fbc06585350dae14bc415803d0016234c037805f044a03c410493ab274e1ba403990f3277a1d6c2758333105a205a9f7c82b08fe002c9eac06f21d948b60c2922d00e5238618380a09057002c466806f21bd002e00585ab1055) (q (ReplayFast.packedGroup 6 0x121ca178fc6975744847de91731cb12e9e5d58ba70ced2eae5d58bb4a7df18248a4c37502ed3f1e3308fc6a26f294c5338a1b0b6e144c21c91369f8f121ca0285ab1c6a3f1c73d8e731bda29747268e870c121c440a2853b0df20dd461c85530ab246e27e3d40509960d7c18f840705020894a268dd3285a4a2c70b4f8da812381271acb9317622dac5cfd173171121f62d384490b56132c26184ad005e007c0b08415280a3e0416b84870cce19845cf914910fa0d0471a8d5d1cf639cc6f68a5d1d0e3a0c21c8695028a3ed271ad4131f0238d243ec48705ae50147c084ad005e007c0b086670cc22e7c18f828105a221f25cfcb9f286e508c7de941d224239647488a690b6e1a7c0a28fc690fb12b4017801f02c21054a028f8123424524a268f8d10fa4fba7c6cd5d1ce64c546f6487d9f1a21f40a28a67262a286a9f7ce971aee381473293ef288d51367048d7b262a3a6a7c6cf8d28973e9436c8f9e90fb34cc6fe869510f9502634a8dfca7df29dc0a28e049ae31a4434f8d709cfb1a4434f8e7ca6431a4434f8dfe9f2b16dc6e54f91828a05044934f8f8abe4fba5d3c6910d3e2e9a7c6cf8d1f2a3e447c784711d7d45265d68bb1174a2e245c98b470d2a16dc28991488893112429184f9254f0d8c375524d8ace34a28b9c53b11d13f168c387069efb16dc119843920a9244e0a28141122511261b1844909861bac32f92a71ec31d14323c6ff07a511261b185a7095a00bc0e88217043a0f3c265831f08920a743234867a6423ba2323cf9d095a00bc00f8161082a108c21082d7090e19a47de84c30dd61c1c32382d1254e069c399858310ce3df46f48f611f893df67be8e4922e649344d84f7d9efa3f12224c449095a00bc0e88217036251147ce84ad005e007c0b084872811511e2db84391f6550266778dd3288e502471144499f3a12b42118421090e130c22454499f7a2dda224c31f079e0b5c37587070c8e1c249539405053a00bc0e88217043a007c0b082d10af64f0c3948448a88f1fc4529544586ce1002a21c4f90dd551067de8677195a1a3c654543f8aba155a06dd14f0359008e01180db05f950f606f8264a8771a3c701543985ae121c3468676a86f3ef474f8e950d1e19daa1ac3df195d2e7e7de8b9f0ced50ce1af831e9f87157486a4ebf9d7e35da71aca491c7a388c7208e351a86051434a85131f8550c68e78e06a85f3ef471791211c6550b62ad8d42a7cb05149b24b9f97461a445cf4449834e2e5c9f2893e854f11241538636a857051433c94298dea0e5aa13ca7d028a382aa12c69523a9508e7de8e75224239e2a10c1450735507e14e8636975723945d5467b8d3e183c33d541d9f7a37ec8908df6a837156c2ae8a1ea833156c2ae8d6a9a133ef468691211a11505e21c88a2a82b0a7418f4961845a2582a09cd33255e3812a08c233281f144c2f7540d828a0cee11981e284eb09d419d82fca8171d1c3a2871d208950260a282331eed501638b8744a807048c0b053ff846634529f8c55b0aba351a9f7c55b12dd3d867b0898aa7cb157c7ea53e3842e098a9eac361063d4f165c88fbd17254f0e5b38fbd16d53f167bf8fbf0bca3f12995c6f7072d414686a8a7a9f030cf43684f7d8ab23df42f085e72656153c7c04f7d9efa44dc2f19050879b19e437a860b079a2cb29ded15716454ece2ad855d16953f065db8bb322422eba7bec54f1f82178c7be53af8aba157c49f520f81ea483a9d5c22102f541e61069078a3e304848f840cb81ee032a034c0eb00d14e9607a93a4a72710349c95385810a4e129d3c43511d94bfe07d92fea65f0194997413781e204da7acc2111eb1209e10b8826919b045c46648e18082238279fc6911e7d070e10781c2a4ff03bc93f47cb807e1f2a1e3c0ef078d468e0c591a285bf0cb416f4f2781f23c9a76dc0f71db53b5e01b8ed6908b1364422482b843e20aa012c21f00491b9608086e49e5b00fc79641938432064a9cfc129273d194e19f86529ef7086c7bd4fd181fe3f4240fc0e9103d4e5e1c083d08f6f054c8de467f8cfe1eda3b9c33b0ee54c16982933301694d8632f846ea667007400f932785ee038c25353078de61652982c0cf01a20bdc01884a6a58b13fc960c33d01c94a8e3078678a4fb1bfc1e8525f85120c32916c3870771487638283bc823f062c01c811ea33f0e041e9514f82f24b2c0d75133860216d2822c4f9067a1a04367503580b205827f9c43b11453fbe48b89150ac224927ead3b11dd13d869d88ec32762061c7664f3ba5da18b43058dbc9db33afc6ba868f1af53afe34a86911add2d0e5a18d2f028a285a6e0cd75086a3702483ce01087636fa41bc037106d1e463c8816a91f306749ca48a784d60cc4158459d81fa167244ac04d024206540ad48919392273421d89ca90eb03bc26f8fd8908b10342588490907b19249c7454384ea150a41bc0e9260e01ca415c4f70b3e1762414c62309361a0a413c1ef26c20742366c03926091b2e36580e30d99205617683188e971a5439d46e58626015c05846ab88fa12dc02180ef09b6102c9cd87eb0fda1ebc3ff84410abe14622e3c05101050ebe00f8466855f1c3439440dd86ea1be206cc63f272d032e0f08f3a80db07b40594069807e20aa02fc7b5056100962cf81d0801b081400640218bfa14ba00bc5490e0d) (ReplayFast.packedGroup 6 0x4dc26d6d36518792d4e2d285a70b521a746428dad16a532161b38de106320c6c02a80b3019e040c6424dad86c6344a5a9c69d0b4e16a4243913716a639cc52e8dad172649f621d9249828a38d25a9ca4316a605141cd839705020dcc18e83d7012a41460d8901496a72e448288b52a26f44dc5cf8e3ea26f1a742d385a9090e2e7c89b8a6b20a228aa89bd1371a16414466c5137a26e051419d91cb83620f5289bcba116ba414621d84bd20a2228a890c10301654146140809506393f067f9836305020c6234ec6650d3937b614083949bc313b4a214bab8cf24a8c3768df30cba1ca46fc4ba5850218c234ec2d70b52121c5d59007280a47345d28de11f7a1a7470382af1bf91a767de869d14f24f94627469da39a37b47de9081055e1a726f0d1cd174a38b46f092a31be537869518a6527ca30fa5d2cde11cbe3ef41578ba49cbf2e749518b9a9c6b4cac2aa4d099b8615746d64bab85ae121c5d58dcf1f7a374a5d5ce3505ae169c2d4848717561694684865d1cbe3ef47bed42d1c45397e71592a31c59342616b8d091f7a29247de81451cc6366a684ce2d05ae29140a28d08975738d416b85a70b52121c5d58fbd1cbe38fc6f6c5a51bd9397e7de8e5f028a42046e18e638876155a72fd05114f12eae71a85a9090e169471682d7175637b47184bab85ae2eac72f8e3097572eac52c4e5f828a420271ac2d7090e51245bd4ded8aba388c7de8e1e9bc32e847de8bae9a270a7418c4c9d882a507a0e7c1cf0996327265cd27d0e89328634691e4993b0d8c18d4c95812a3f3a649c0ad063532169248ffa974f021c0429014972b195433549b1846608ac4d8496192c2281a490c23312412cbe2b390d4839f16bc0e74b27805e007c0af4a718d3e3952534c02d23a1294e2ae8e1e944302bca0448c39f7a3a8233dc1b10fe111261b1831e87f71c4c1e6c3e30e75090612080e4839f169c1fd82d7090e0f3433d8a53165e073c22488c31496448433b8679147e1a3c3768a750cb229fc5ca8a2091872e9c8908b2b0cf206d437a908b191511267de88c31a26448459581b51961073e597844904ea468416b8487280a29a40e78b2714e219dc33c868f0dda1ca45394a7194fa0abc53841cf974e2cac33b8679036a1a3c30386ed1aba073a5d3cb63192929a67de88c3165619dc33c868f0c0e3574a2081b514c9230e6fb8a69118632b2597c2d7090e2cbc5d38c93190a2952649d1210cf239bc6f386ed0e4e15846ab4c85993e2cb46f14ba7974e196464291211cc5321672f8e6c974f3ef472c91211cb92cbe224827523420b5c2439405165e2e9c6498c851f82295a649cfc11bc932161bb81450cf2181c3798f7c974f3f046504b2f9f7a396433b86790d1e181c6ae8e5494a70fec1e68a5314920b5c5b18c92964f1c7430b865494a7169c1fd8a53079919ee16b84870cca2cbc7de8ba70cf632045b18a348cf719945938b2f090e0b5c7de8ba7190a29b433d8a650cba285c5358c9b8ac24352642c48705ae3ef44618b27090e32c48b985ab19452e9e6ee8a51165a326a597c2d714a62cbc6428a3916c706d47fc4b2f964e294c3348b2f14f2473c53d4b2f890e230c65c91cf196d294e64e8a531bc22cb60a2924a964f1d1c224c4f9067a11221e6c3fb0b4e0b5c24383cd164e2d8c4ed8b6b036a2cae9838678879b169c1fd83cd0cca0b5c2438b2b1c6a196c5d34b2b879a2cb4332827523420b5c2438b2f1bda2cac4f286770cf250e434786071aba2782595c2d7226e19e437687f10e4e06d42ae85ab165544de4618b309bdb0b5c2438b8b0cee19e4a1c868f0c0e2e1c6aec71d0ca92cb616b8487280a2cbc3318659174d0f3616b848727862cbc7de83cd165a2e140da89de965f2cbc5c489e3118706d43f8444985fa00c425643fb88920feca0582d7090e230c6ea8d5d1bda3f0633c8e658dda1ca26f6ce091cca16ac6f64e658e16472c6994d5d9c0e448470748c3918611242d383fb1cca502c16b84871f8244dc6ae91210cf21bb437a87270ac2422c51053c58ac2350a914c55d1c4544de2438e3d1c8a196c89b4e5f8cf6397a89bc67b1c6d41862ae85611abd3f0616b84871c863f04890867914fe181c37986f5028a3df27e0ceb31cce45cc2d58e8491871124a0582d7090e230c5b58b7122422db2461c48705ae11241fd85a728163f0483085ab11852e562b0872691872e54890867911862e625cacbb5172a45cc5c55061890e502c71ac5ab1c69417e1dd9055843a04a40e84fc78dee154a7bec3990aaa0a0421386369e67043429a4e6587f6112416b8487281650bc71f8d5da39e3902689cfbd224229b2684c6790de6154a5d5cfbd0cf2230c5354b9f8aba1cb253bd3df0e51230e376922890fb182406e469d828a29ba28bc23303d10fee43e84f909da135c07080d10b4e50142248487095e16ac26584c71f8e199c16b83fb283a508c7de8d0917563a7c5368d131ad90fee13182ff1c8229dc7028ded1bc228e467088c30b6e08cc82f906120aa3ccc28b869d0db2010c7ec83e707f529de16b8b9f1c82098c53b8d5d1ce629747268439028a33ee29d855494ef29dc89b917319f63544689c2330ab6503a53bca771a263a5c6bb8f7d1cc92e7e9e293c3173e2ec27e3c4cb0b4e1124a048fc69cc74a8c731540986be50527e3d40505ae))) (q (ReplayFast.packedGroup 6 0x135c40d8ea11b923ef416b8fc090371b5c1e18e291c660bfc2ae8fbd23ca0cbc8e286ad1036487c92d826d22a92d363d8809913d22e8c5c78bb7173214ec2ae936f0b5e2d7a3d8c6650f612a1e01882f68f631ec404c8b4d16f605142438a8716b22e242d593fb15e245cc57d4b898b562e225acce9b27f62c325a6c665013207640e784ab005e12a427c87b1003e058420a8487169a2d640a28e2d1b3610ec7da8fb30e6e3e9a5c4ce5722e639ca5accb8916b22e7429d843b0aaa1fc40ef84bc969b39a474d8bb11b8a14ec0a28a29887615523d8c66517522d340e787b101322eac2d58145090e32148f2869f27f6121c514865d15f245cc5774c85890e30e4564865d1caa45cc7384c399cee45cc72d4bab97522d340e787b1175619a47504bab9ef2408c1448ac09753278c3d84b4d813212a425580e3006200bc5a682f701c207645cd4b4d813212ac20a8423005e12a427c84ed01c21ec40ec84871ff62e6c16b8fbd169a37841a083110c6e2ea432e92a31c552ea67de8db91186342c72d86770a76457c39b83f6969b121c0ec84a9095600bc0708b9b05ae105421181451bc20c4431b91cf1f7a42042b08d6c928304fc4a047b1969a121c5d48b770f622b248118b450cba2d2a5d4c4870cd2195c5db8ac9175119ee33d83d696cf1be40d8837307ad2d3604c8b671756408c5a68fc30b562d025d5c1d9090e12a425580e1005e3ef416b8b9b83a20f525b3c66516ed2d4e6fe8c111392381a4f6c9ed1bf12d1e1449420964710ec8f28fbd0d4a3fcc25e84b905164c04077921096070e1c978871b0a860ee2569c71b07712a6e60a82af181d2a460d8833a94cf158469e45a18b421c1a532c0df04b92926591933f173128e61b686ea9453408c55f40998b4e02624f1c14514ed273e19e83d091230dbc94d47b18cd22eda34ec7170e81026634e87b10cca02648038891139e2b546088e5f1be9273e8038487139e278c4f6d1e50d1a1d0438b8c151cbe2b624f1d1cd090e37cc51c8df8939f47344e791e50d1a1d044edc7090e51273e6f989c9181922463d886650132401c8e6848716d62d9c5b48b17139222445b749c98e2a1ca204cc69d0f6216a48e6809913b6272451489cf14de299c21d828925cd272624390070b5247344f191cd149244dc4f689c89493299451c8a6a93c7278c89b910b1391278e53289f50c1e1c541ba80dd0e4e152c1cb49db8b5227644f1913713bd02663d890070d3a02644ed8a49028a121c5488b0326ca2d4c54d4a918cd23a62524c1450b4a4c1a4edc69d0f620264803814526ca2a449fd8c1c8133121c64291cd0786121c04c91cd13b644dc5cd8ba11473183c38b87410d1a19ca4edcb5d16aa224638b8ca10e8102664488099055e2e6a448c2af16ad1ec62d4869d0f62224451f89db1472272c2438ac9146e292432b8a349493273451c48918f6222447048a490cc650c2524c69d0f62224456a8d8b0136121c6fa84bd086a34ca448c6650f621a744484a2d80aa02e2448c48711222924516848715922b4c4e68df90cba37ca569cad90cba2b4a524cb7116ce2dbc8f2869f0cba2da2448c891239e28b656d8dfb139b0a247bc4891969e2d9c3058f6516751ec62d487b11492199434e85a90f622d1c2438bab139a2242513c3752551273624389cd13ee29b45358ac9187127362438a2b145a2b2432e8a26912327344489012975716a46848baaa21728944f6c9ed1cbf0a248674d099a1227dc5224d09944a2ffe14493fb0e5a153c4514bab8b52272489b89cc968f121c4f489c513c62d1c32b8ac913c12d1e24389e313b2277c4fbc43b1f7a12f41828ff28f63199434e87b113ee2a1e2438a86960719a46e14a9988424e0a543c14515ca2a1c04d84bd087638b2543d3fb1b6927de2438b59150e026c25e8433168d1ec63d889f7028a166c88583d695232a6489b8a908f6319943d84ac98c1e1a7c339409981323ef23d8c48728920f0c5bb8ac9013310ec8f2832f097a3fcc04d809904da1ec49804ac996ee408c59c49f78cca27dc5648b030b5228e2581c2d7090e3ef42d48a34959327dc34e866505ae2eac58182d7090e2b225d5c48705ae19944fb93c296072b546c594131be92b267de8baa93ef1a7433282d7090e2b242d48b0317fe278c4e78a670512166c9d090cf13ed2ffe2d48bff1f7a4a8c61cc65d14c92ffe7de8a6a960716a4564869d0cca2c0c4f189cf1452299c144843b0c612c0e16b84870b4a16a47de8a6d1f862962564c69d264e1994999930505ae07640b08c391a12397c0a28487160616942cd93a1159210ec7be855695932b245ff828906ea0e6272fc2d7090e50aa684c487190a121c7de8e5f0cba2e8261cc2d7090e5054a0e8145260a121c58185a50b36342421d9365274250fc61c4d098e4a34248404f198e4248b2581cb031b6a026c78c81e9097616942f28e72a83b051416b8fbd0cf21bcc2a9855d0b4a387aa0ad4491909504e144830d81360c32993c02d005e4c9a642ca87173a2d645a9c43b013612f2599c05501651a76334869d197216a45a98a2f0b4e16a45a9869d190a2ccc66d85a507a20dcc1c3839505020c641a083f707fa08cc6f883e318152cce5998b71282616945b2541384660f441c388dd162d2d4e34e8cb916a54f7e1a08318a60f48a484051378c16) (q (ReplayFast.packedGroup 6 0x12e425d843708522cbc2b48397072a0a0c1828b2b022e48544664b2f9bca363c703848d0976025460a83750bde08948678397060a04d459581b103fd23a64748b2f0ace4d9c5ef4b2fa2ae2f7c28691c50bd2303c2d988fb8e3a1d12474cbf3190a3462337cdef26ce302a2decb2f11f630143378d551866399c47788f115e6369c737855b086614341ba85510aae12fc2f484b90de614f429f8147012e138c2de839505060c143a786750d4a1dda337d4570cde1ab46c08f2b1af119be6e18dc9180623a438985b706ea16343378738980b15748ab8c0521aa30d2602c55d22ae4f5c602843317e23cac5f54c05a1aa301247dcb2f03b20f0c6f38c3d1b5e358474688fb11ee51047288e8528b20dd4219871322be1be424684bd27e2083c30a8613007e04ec729c1bb23fa1d4a6f3ce5317f215849148d1d1a9612347ce8ac91abe195c6ad4bf9a2ae2fe45f2903118512cbe78c944d1bce34ac5978de4a89b5174a2d8567289a34e2a2ece071b1e4a8c707545ba8b6455c60892a3182d516ea268d909e3337bc8e78df0872716bca288f1907264e840d89459200e16cc4598da71aaa14342ad85e8a8b336bca208e5122b23a121c9cf19070e0e4c1e981b11c36515e9a487f11b92123475943939b5e35847288e85091a10cc1c9865725353c666f28e071b1e12349d08f1925e1515629d9158a8a70074018844ca8a3299c396544f891a2caaa26d0d50ace346469592a31a65394e6b18e53289a15849eb53498a764d22a26cdb10866358aa24c4470c6d4f3661e8e7f28824f3474254479be2159c69c5443987a156c5f754419ca214ec6f753f18aaa37ba5cbd3f116962e5c2ad8b6ea7e34fc49d9856716754fc65a0856116c94936605856117c9299e53393f1249a375aa1fd30507a150e653393f12706375a533cdcd14ce389aa1bc72728631c2c387870d189950be9d081c5285b05d41db4b398a22144c59c4e718e2e1d148d784ff0baa034c738542b8952508e27b84f90d39507ea0a8726a83b183c3478674a82b1c3c58c4bb5970216dc5b94bad96b62e2c5d692a31769504e0d883d2a8170f4c1ea809126094f0e047809107a94e0e2b5856712dd4d4e06480d304ca4d4a999c1c707a52c8e9d081c716454c9e4ce856d1a792c8e9d08b23038a05d294dd29b1ca1413e2468818a097412c89285e7209d412e2f185e120954c1e82691230bca44a2982c38d071e00ca6e2c3870e3e37128d6c3d507a6024437f91aca5f70cdc17b4e71843e39c28d6d1ad07aa4b9e19e874296470e1c38f8b2307814aa61e8867f0e0d4a9e0a591eb04754a8e24688e8a5373a246d78d61091a423a908c48d1e7d472e307869f25f5442e1678636a103144436d4fc18dde19d42c882d723953ed612884049f671a3c36d4fa78cb2392a7cec691091a456c33982d70de60f540d891589e3306c416b8b2a9d0f1a5436d4e7181be46b2726c3010db923a687d88e903621bcc4f64df385ae0f526e2c3d10a8648b2684c6910ce6326e376873a990b159c8ab4c398d1a1b725d8c34917352eae288809b09752ea61a486dc97470d245cec5110dc12e6e11983fc97330c1c1cd4b91858a48b25c4d40b19712d9e0f581d096bf014c0584b598b6e1cf21aec35d05a92d4e2db8e12969b16dc7134b238a860f42586c7270e162e0254dd157188d29ee3858e1c93db0f5416b867891871c0c1e843939d1a2b2473f40998cd20e4c04c8e07239e38248e6900716a5073e1f183f6813319a433288c314f60e4c04c8b0d039e401c24389ed200e47349b38a9a961b12a42a08a878e121ca46eb4a7b8cca2a1c1c98a7b1c1e121c8f2869f0cbe380253dc39314f52a1e1c98dfb239e37e253dc65f055e473c70148c387262d8235ec53b1c350e4e04c83931186073c3a38cb909f21af454384ac918702641c984a909f21d1a3d8c60b01ba2a5a1c9c66907251e7e21d84391a410e4e3d883930f3e230c53d85ad1936286a53dc5ad14f1230e2d68a7a8f3f0e4c04c879f0cca121c4618b0d22e6388a586ce671f863932461ce9b17622c347598b231d0d1e7e04c81cf0f3d206e2ad8a48872719a404c8393103616ac4614a4988721542461c4a90956038c0708031005e0bdc2d68b9a90370e4c04c879f0a4a4a9c27c8f9c90170174228479f89520d8c6f047358d3e1c4439c43938cca0e4a356c4330ab64f5a33dc2bd1e310e4e40d87b10132121c356867b0f3e14ec1c98c390c1647947de82d70b1e1fc439a8b66872714ec385880b0c1629dc1c990d49017294c86a479f890e1e7c57989cd18711e7e385879f0c1629dc86a854b07271be42a7839311451e7e7e18e488cf71e7c33d9173172d19ee29d870b22e62e4430586790df20b5c1b9867a8f3f2e0c7e18b8c8d5b121c5248b4d0d5a3a8458888c305120b5c86787f118aa06c496c46ad8a761b5c1e18b5923ca3ef453b832f0276163c3f884eb041e06ec3cf880b055e1ab25acce790aba1c9c376870f0fe219e462381b105ae4b625a6ce531cde397457a8b238aba0a248aa4a4997462e3c5db8fbd14920b5c1c3867a90371ec404c881b169a073c17f83c3090e473c5ac8e77164636ba5acc2ff16b245cc5918da696b3396c7958db8969b206c04c81cf169a2e845ae8b8d172e14ec9d9936e969b3f0c5ba481b81322d340e784870952) (ReplayFast.packedGroup 6 0x2b769de915717fe2a7a4e1cbad0726270c57844bd812a12f24e1c39315ce0e4c71f839313ee2b744e185a919ae348c2d789cd16b9348e9518ff305122e3266bc9cd176d270e1c989c315e32b742d485af15e12fd61c092e926662fd24e1cadd13ee0e041c985a913860e041c98e1b28264d224e1ce6f074204d40a990b5138530d61408f7897eb4bc42a1942e96af1c4c5ac49f793ee04ec70f8bf5027627dc6e7855d19ae38b42ae8c350e3e4e8497881b105ae1c9c37686ef16ae384a61ac55d1869335e0e493a1186b455c60e4bf593ee2eb609d83931c612d5e2c8853f0ce92c8e2498ae98fea1d9a572cf790dba0c0482d453f8b6614fa56ec3931bad27de4fb8ae51b8a2b7456f4ae595ca2dd44fbcae9173e2ba457285a913ed2c6614488a30a9e0e6a4fbc39313ee371461290cf05122b9a4fbca89171a2ebc4fb85af16b92ba65728b611ba627345664ae58b522b9457485af1c22388c56f89f71b292bc67428e5115fe27dc6d74ae99b9a2b962d48381072616bc5728ae90f6e054c1d2828115e2157499f8c1918022fd2578caf11b3e38fc4fb8ae695e3399c7f98da695d32c8c574933f1832252ca268bf495d3386c4d3944d1b3d2b961c092e907262c8c6eb8ae522ae301a572c56b13152a3e21d84391a450e4e54783930276387a547c3931c460e4c54785af15be2dd46ca8289114610d469e4add8512433c60d4a8f8b520e4c2d78e110702504c6e694551b29257ea0290310ba91cd672f8c0a8caf39f432b8e8a872704ec1c98e2d02760e4c2d48c351c66384c95185af1b2d0e4e1c9873512be16a45478b0315ba374c9ab934513452b766178e5f15e12a3e334860b16062a3c7e08dd5184614ec5134a8f95ba0a2433092ed1c29257e39a8c351c8227345744735986a257c54785a9176a2b942d78b7b16321cd432e8b8696334a8c5a84ae596062c6439c8ac596f61a445be495f986a2a3c5c043938b5204ec2d78393186a384c7198d97254638b21c9c5af186a16a41c9895f158a2b9257ac4391b212b165628af5254619a471e4af595d22bd43348eb095eb27345c04ac59b4216dc5628d9b0e6a27345d6865d16ad2b964af83930b5e16a456e8ae51c2e372c7f9828916e52b963348da492bf0e4c2d78c3512be2bd457249f7891a27da57ad1b515ea335c73692a3134539b611a85b70bd615648db92a32372308266bc6691b39237611a88dc95cb257c1c98c350b522b9466b91b7160630626c9c2c50779335e33493f095cb19a4736495f95ca16bc8da839319ae336c4af8c0099af19a466b4ae58b520e4c3348cfc872716bc61a85a91e7e2b941c94b8f8dde1642572caf5171e3f045724b8f95ea0d247e08b9d1b352bd65748da11c8212344fb8dd8872730d42d485af07263cfc57a8add171e1a4470b4b8f91e214446c94af5971e2bd279fccf519ce3f0467743938b5e30d42d49441236a16bc2d48c3525360e4c9e68ae51e7e123456253cda36a51649e6439387262b7294dd29b15d151660d8919ea8af14442f7544d8abe3002a20ccf519ce33bc79f848d19a53f062db860b0d223f0439c4e699f8e0e5a5c7cb8f139a39a29f8c5b71c314f369e691b70726164437787390d222c0c610439386920e4c4cd53cd86920e4c90a529b909e08d44d4525b8d22416a58cc713163148a630586f8a42b16dc4cd51d3851246b61ca86f50c5930e61a48c39235d455638b857d0e61416e3058674a06346bc27f94049f3b13dc2ea4f2ba35e0cf49cb4f1985120e52740c48d097139c659e82891565394e2ad8de788724f5a642c14126c930d68d681c91ce1301620e846e980310ec9eb4bfd826a15642a94bf980a6057a2b4c5691a5123a64748d3c92bf157c4af413b8b5204ea5f5c0e10a5d2f7634685b30d392cbe27f85d49657157c82c413b8cce04ec58ac38123a52c4e8f487ea951f0e041d081f383e60f4a478c3490dbd23a62b1899c8ad315a44c548ab8a22143469a48a98b665012450c69107f521c61b98dec90df1234472485f8e223502409c68f175119be1a383430ef1195e3478e808b7b03442ed45b989ee129a29fc68d0e8114f6136874f0f86496a21ec4b30dbd0e4e11a83fc827716bc09d8b9707262d745a58b6f20622e321c9c13b0b5e0e4c5cb843d0a7a455c58d453d8a7a40c48ab8b128a7b455c58a443d82760e4c5cb9157162d04ee1c985af027510a62d9858e82770f0c0ec85bd085219bc399843d027635546198e6711de23c45798da70ab610cc28685510aae17bc2f484b90a7a14fc0a382090912172442f88128277076432b8a670a760f0c2a993d70276051c219842d17de22ac4548abf1af2457c8ac85b903761e6c42fc74f0506433a32bc53b1b863494601855b06ea217c6df86570e3a371c8a588a0887b1574474843d22ae15745f1843320b6154221ec8e90a7615741e193d722ae10f4219842d10e221bc5f58a8f0aa645648af813b0b7206ec3cd915505061d3a474c55d22ae2f748e28bfd0e3a195c60088c98a26228621b85e88cdf19bc6d78d612882394474293cd0866457c94d889f8b664732337cbf90ac248a49268d1d1a962adc44f88a1091a0dd4387853b0fe20e5c1ca915f0df2045c0a38283041e184c72944378b661d12214c66f0b7a23a460a8de51a6e381c4638ad91192363c1ba850d091a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c1aa2fc12928bd341e026815e941b041413249b982f21efc066801b0105249e4938d0712d208b45064927924e298c11589b8924f08d41198926a5a311dc96854bda72a0b523ccd20710911a6e34d8798a977017415554b9a54600cc0a783a0a96f1c9c376862ca96713dc252492fa96624bc2ae892ca96b2b6457f855f126152ce2b58565159d37866f086b30d05297e12283fe940b297c50254af8542117252fd4af14be473c530866114b652c634a88aea95f19a48e78a60850f0a1c91b54ad81f613748ef54838c16520c316406b80d6502c0948032a9570bc4173813aa413085c047810d24114a6607d9298a95310340248752a94f00e408b81db01e206f4a2c8074a94b084c42454a389ce4e6aa50c4db2735527e270840f08bd0be608b8203037909f617c82f504fa1a0a09bc5e3041204daa4ec12900491e0601c8780a937102c239854f08813e063408f80a933040c27684c50166007c25254978c321a12a4ac5110bd9524e3588684a923426c1d590d8a91f187c8084fd58afe3f5247fcfe711fe3baaa46d0dd0c7e434aa45c4870d05226e14492ec823b047408a85528017002c44d5489828a155aa43ced50c7e3b8aa42c37d07b60ec2a41d05b05020b5c18c53a585da4e5a453d01105da230a3ddc26b0f76229a065c03f01954bfe19492fe9e3705fc78d48e181da23823e5c0eb0f95064e0908192a4371c6c54b48238306486a3e8c0630fa1104626c84108b7f11fc01e8074800306149d28479232a208c00880010b7d2e665cc83fc86cb4a8c974435786ca0d5c072548180b646940ad547f809a020aa3ec3410dc151ee38b8a96a8f3016c2265477870a0e82814c2e707a9149e3a1833d0a4e0f5409781d08d771aec81454758a7651ce09f8552a8e31004992c339264951be7d08ee903023f92a36c0cf01a21b42a35c6850ee61952a34c16f0779519e07e80b4a8cb1c0c37d83ba8c3b187414a82b904fd51668fc875c9f8707fc97e81a6961b1c2c58646518ca21c1a4a1c3df12852f965f28fc28d731abc35c82fca883033ca1e53b5842e47429d8c05b02bd429ea208d16a14700cc0e3940a86b30c7418f835905f941ae66d85611985419e9d88ecd276a3aea564c48d15914196047809107ad190e851864320c929a653482f49e8f4344873873721d13d0e04994589e6f3cdc8538f47060a41aa79bcf3706020c1c7a14f379e6e0c0c8334a8b87c60f7c54543cb87be0f2aa31c33706721a12a30c33705e92fae0668beaa8bf08740ba527f808649faa2ec27305f5516e10e812902e5516620a8032a8ab038c17a4baf975e2a22a26c67105c1511e21084a4a49b2d3470d4be5a49a159c5f2544383da07c40d753b3a7662c428f7c71323dd510665e83db18a950be1ef83f8a83f43647f9d1030e6e44127d5c72b1c352f965ef8be50aba2fba73ece7d1f5539067208ff2a8270f7c5dc53cd807201d29e2c41325454e0e1bb9334a64f4e0c99353bd877a04b60968706975f2cc416e8baea7673acc16e8cbca6671a2435a82f4a5cf054401952a387060e140195215871248528c9c05723254a6e55f8aff0ab62b6291fc221035948561c58032a36b13c42974ff398c60fa45ec4f959f2a37325ebcbd70d3e2f527c7d1010e6e435a79fcf8f1e7e511a7f6c153074d2ef61ef83e317793f0ea218c149f8315745dd4f8f9b02383c2ad8e8c9e7f15842ae8d629cfb39f47f64eb1a1b2432c1fa90429d0b0f7c1e4495b87b6256a73ec1811de939be90a899c8ad33e3c2b44e6d98b20fa45e54e4187c60f7c5e34e1784420eda6d2c71b0495368609281270e0d366e06880e104c9092e1c583b88483092c1204d9787be5092691c50f0dc1335e2868cd696b71c3471d4b4996b614345a44cd78866156c89a4c9da4621e8a628c5a90b5e0bb430c86890d0a13e464e84a4986b37646a48563135130466e5856513352d965b28dd297ff375c4d385631a8d2e4e2b0856d13152e0e9e28dd296d7372c2b08d3a96cb268c2b18d42963b0c1c41b4b198b5a04ea3acc6d90eb12c363888e3895f7104c2354aeb93260e7a39ac43b0e692b5692a851c8ffb1fdc3fe4a978af21cc2529c6611bbd27de1f193129387198461647b1838a0f4a39ac4391a491cae29d8dd68a4f4b9c1e845218a4e148407243938c1e19d209dc9f713860e4c09d872b21aa38ca395ca531b9d0e4e395837307020e4c39a8b931e322bea39acad51a46270c1c9872b070e16a439a8acf152e2bac387853b0f611cd658c873495ab270c30583930e560e1c1c08373163a2d9438785a9247e2e0a1c9c3930e560e1c1c089c3161a15745b58c111cbe2b52586c72b070e270c1c989f715e3455c86a8c5095bb093484143938726270c3958387139a2eb4586439393ee270c395838707020e4c66b8b6121aa2b72395c72b1c461cac57889c31b9a2ffc56f4af18e562dd497489c30e564c9c57890d513852bc639589f71c511cae4e18d230e5630d457885b7175a0a241e983951b2b06c437b85909a471cb44e14b0da2ae2a4a395cb0d0e560e4c66b4b0d93861cac6918dc51619348e4e1872b283d335e9d98b60986b270c578870b0b521c9c5fac55d1b952eb62ae8acc8e57270c5788fc30e55264e149829f00651cae4e192e917ea2eb44c9872b18212eb661a839e95e3270c4fb8b9f1bb1) (ReplayFast.packedGroup 6 0xe9251dca7b147621625b6c059009e06aa51dc70b1c3a2db435b8a3b27da3842abac29908b9491e1bf845d248e10029f6cd3b0b561a3436d850f27da36125b6c70d1c2928ee9a68e4e82b300bc00f815893cb28ec09f814113c928ee51d813d16d955c65878aff0a222b2a2b5d5710aca15ac6e6557389da13142545323812613dc99155719c4e157c6eb556f9fc63e7c0c08ee69f3b087c7ce546fa8de55bc7b4818f1d8555be0c481831d7555b616483feaad71c6c1dd4f05978211fc7825569a6d619aa569ca6315a54ede0428323060647724e5d3b71395559e3c1814aaacb4bf41e9554d85da1a225b3c49d0d1129a610b8a692366048c5b349538e061bec1dc495181ee55324a1c94312a20f8c1f48952aac707848045561822a0eac3dd46e786721b9c1b841b381f206caaafc6cb0da613e4344555d89924ce2aadc5f92a35556601e847f1899555e324931caaab066c0ba555385fe0d3a5eac32317a955462608530aa9f11e4626554d86521dda902c4db08e2481213bc277076a0afaaa5c6190c6d5526324920d107a19ac20f8636a577043437184f32575551e209883caa8b14c42d58534a663082499851a1821e4682a8dc4f72a35550e34094d2aa4313c4a5ac5f70ba951361d582b08ca31fb4a4f44ad895a169c253464f8c9e1942a1ac7410df61a0a91ec4df066a1dda8d0c3392479429e078819100e940be197944c9f9b007c0414fc1900614627dcc471259d3ebe37385349ee309ec17e4f1789b23bfe2068492825b04ac0964d0d8db20d3a65ac207064e205a62fc41b0f39317600782b0989b03d403b4bd586020d3a231c4e908c52f4e0b883ba97a3167c8d04bc381f6137c36c851d205e0d3a5e0cbc11dfe11e489a4bc188e211d47844bbf873e46f402c815a955b0df499a4aa786c65482306c60d1ee12a86a1a8d0a953f2f5465a83db18992a2e6238d0d07b632c2541ca8317a60fa462f4a8387c60f7c5e0496997aa0f8c1ef8bc292b7256c5468aa107d22ab24adca8b153e0f6c55349519286256c4b44943928625424e5d0431d9a06247e649c59c82429a4ccc99907be2efc1f18fc0933339b42ae8bd107d23172497cce31416051459b492d925e52d2494c9411331243e4878929139605044e24929827a04fc541490f925a243c0a289289e273c4c7d74f159e2a3ee425a8f169e2b12dc2588f14aa8306140b5553f843205d2483c9071d251f4608a87d0aa6f0224a9b45418b9615029a3c0e9268d495602981609f23016c0b04a37a4aa146a4f4c01108bd27861238604923f247c51b814113c1250e4a1894492833e444a089e8aa7b040c26891b4a8270a0440a4bbf87be0f8c5df5277821251fa67ac919145e158c5084c9987c6504a3e3cc1719160f6c67241bb9932309c1ed8cf48237046c3b587670eda481c3cb87a90f8e49dc0dd535d8af2174a263c4c70b2e4e227a0c01d00621142791c60f26b9235611991c2917f22fc2ae88d491070b744414f1f811a0244791488381260234048808f01363d0478f848d036a220aa9dc027003216a40ad50b58b66401a420c8fd1082034c064808d011e09940ff8135216a232a380c0930122023c2d187010d1154e616e905aaa6f0cb43e85295806e4a54a6b4855a50621529c6c09301224e32a9ac281062d54ce96a8686a07340e40c28fdaaa6306047cb537f89c24dfaa97c09301221a22a96c1dd04754a0e048808f250554ae14c8fec80470c7418f8023251954a604880932549549e17688152a4b0c74a91c1010165548614c8318aa3b0dec09c8396a4bb497440f4949aa3a2dba499c105262d24464998949028a2442a8fcb7d0a262cf2a8ec43b16b9546e2cf9182aa331bd41ca55178fd22012a8ac1c927413fee7fd813aaa2701e4a88d295293d543e262810309da14c2a86c2ed25e1298e1648400940b2814531550b85a6101a159c325056554263b48f2caa0f02a418f55058fd21f72a81c4cf1f513c76077949f09663c72a80c2bf05a953fe10888488b7f03d42df54fd828a287aa7dca61028a37baa0ccdf9283239daa7ccd59283234baa7bca3d0282279aa7ac24d035d53ce5bf8141134d53c649b8919028a262aa4dc047293539be73789a8a9df0ddc43c54ed8e260fa439d54eb8c3e1a12a38c21b042e3d82818d031280a46bca388402a9d3187c35f8684a9cf048c01254e587b645441fb93df85ae4f7aa71c0a7063d53861ed83f6a9bf121c3e2526f81e649baa6ec0530171536e082825ea64b13fc99254d9843e0f4aa33c379072d40261fa832720114a9e08a8205254d4dde2d29376a7231034249939108853ffe02594669e430fa41be83c89a231a4433a45a18b420f5a630c2ed07aa0f44381812f004a1a22306cc611ffe3c82147c307002600143da87690eaa2384147860d085e18aa357c6af0f8931860f08f20856b0cc415a4bd59a2231841f48bd498cb0b74632848d18d5535e07480768efb081c07c877ca9ab1b2c36784ff0e89534e19e82fc9e5313bc2364b8f8b6e2e3c39c4f219e52076c7904fff83be3ffaa68c7a90f9d4ede9db8191030a3f92a67c0370139533613d82f4a71313dc9c454cb8b0e0742a64c03700e9531e06680e10a6153161108178a3bf0224191830123bd530e0ee8041013d53063f38770a97f041410c8264a4e703e49395307a096)) (q (ReplayFast.packedGroup 6 0x134c7d44257aa9a13e480841118102095c08855fd8a561baaafdc3f50479516617c94592bd50bae31282eb0d0954c6a988edeabf30bb418d544d8ee60ee23c8c21107561e44a2652c581224b126c4cd1f1b1210e46d955f7819a038429a55f58b6e352255bc4b10ce524f62b0855d156d248e4f28923028a24f2af9c04d05a24b5aaf8c21902f557be3a193250e8957b638f83bcabd700e4078818b00e557a616883a6abcf043c29a4005a20a41cc87e90ef000a426aae3cacf15622b5aae2d5c72b894a3e9ed928f293d4f169e29006abcb020416a4b598e222d62af1c0ed0ea157862898fb28abf157ca3a55df836a489aaeec21f03a5562e29d81b51166154c2f191c2ab13157c2ad8914aa6b050499d54f7812a54d263acc9918e9490e27985349ed7121cadf4ebd8c2e18da5b8c0ef29ed28fe0da924292833af40c48f6a925325044948a3f027a2dc2aaac02f003e0582aa9c6c30f895546aa887a6a53f017494f429185220a6c019434d81ee0d34a68823eaaa3481c8fd554fa34a3e42a7bc4b309b23f6249fc93f29ee04fc09e8b6e927f265c4928145127d489e1ed9226a6d310cc286855b0aae17bc0f084bea1830ddc9b44d03a1ae430436c90dc94bb10e4a444275859209d418b432d86620cb484449b384d60a3ca2649219242340c52e822b136525964da89650466248a9ffce8927fe29f2aa0c469057e0cfca4b553d83b650ba545c233285d2a0e5418a8aa4830f7c920552d8dfe1c147b85503825e0752a6bc70b0e4d533e32d8e768e171c3c3858c269043080c41043ef842a0fbaa53c203294d5136198944ca9930814aa054c3a50640c2a5fc0eb29854a6626f9298a7b713849ed540789623c5a7d7c10f1f5d3ee626d8fb8a79f068ca3f53bd8be654f2373c10f0dcd4e6610c9554a5ff03a4a6452c1806e535a93dc199297d3e0627c8f80a43b060ca5242f983b60be20fbc1f72b1147c60f5958a83af08740eb518b8206540a411c115104544be1c593bc8823135c2084bff803647c25adc70b16b523a64748bfe9f6f501c4244f9d8d061a2427e92c098bb03fc7d4406d81fe01b25e1c59f1f392086075952c8ffb138c25885e5108a1ff479740c7a40e48bc62e80c68f7b0c0ca6747b580c608443bd40058f6a00147a847b584d603643d9875b0082553c774828f05a6432a002c26b01b21ef43f9863f240a439491787cd06660a0415687b521ee132400290cb05aa03ec36c95531ffd1ed613580d90f7a1fcc31f920521ca015c8c5922f0f9a200c3da833309d2019c207927b10423ba486580fd272a03ec97f8bc3225e3edc1149042a31709ac06c87bd0fe618fc042808b11b23d4487b865b0cbe543c87e920521ca44c602b84150992113a897d19903323e847f28045022a1d32002c63f27321ecc3ad8821000a553c89748218c7e4e643de87f3104244be1698ee89e0b13b4aa843ef866a0fba781c59f23153bf619e86811fed3bee37e921c97833bec5e0847b08ee11cc77e4efb9e0a3bec240847d1e053bee89784831df53c16782913094134f3c87649638df61c0cac14921924208b411a8a08924324844b155db8e4e1bb47b255918a764f5cac8858eabb30d1434c86dcabaf04fc7bf453f8db614fc2f44c93879e324c9824fb1827e3ec2aeac175243605eaae9c71f20bf4e841c3905eaba30af41db55cfa8fa101aae6c7190e6152162258fb0903b521440e9150a27704fc95c4f059e0a44ea689c35f1a25572e0a281e2ab9316ac22555c7ab8e3aa434f8eaeab8f1a4434a8ea4ab8b3ab475a868f1d6540e681c8ede9f5f13cc7d7428f84d601941838041010a1ed414787690eaa1d34927951d0519570ea5c943582aa46f28e0c209040e47022e7c0e50b9e1b14a1a55c181360c3aadfc6bf0f8956f638f83b8ab771a243418b93867a1b4a474cb9312de159469445698ad223a46e65235811248d2adcc603218d56de02d8450ab6b0bcc13f55b386ee0e62ad8c6950c8156be8168fd3030a3b521e2d089078a4242ad6c22b238556ae1cf95a98dfe1cc2ad2c60926e12b069e2874495632ac42ae95a515822b9aad3c68d0db2569a560c661157615648b88ac10d2a1b6c2f093ba9563569455855a785821d22ad2c55b1599568e26d851aa983010c22094c1013d36363e98688951f2a3c69a84351b19000626d8000ab43081411d4f25830a3c92939c18d24e5567e0c69220a94f062ca53559d827a050450046c98e3a172c3648740a78b100c20093250e8501be03793c4ab37016c5938450ab330254181864296d310742334a65803a00b40ad493b819e299248fc05b2585031648f80c5027e051449d40c5932204f45b440c38ade201440487e90f4e117c06280c30475565e27385e308be545c2b755958fd61d7422f80c300e9333e1ed83e9199d564e27684a48b87138c2f185c2ab2312c42f451eb831a49cc8f592208f03045c3c0530d89c64c329dfd54f09b64efa9bfc08b26fd563e16e941cab1b048c0e8512180a64482ac5c123042e0742ac4c0ff2b0f014c0595585870a1efaac1c41d08d55606493826120852f365de8bccaa3f547c5ba557f8d120c7427c938aaafb00c417a82fb067a20a2abdc85b0ba555e6176831caaef46cc39881350ab2155a538ce5d14e2395a224c29b08914fb63588742a59b1ad49664a7ba546) (q (ReplayFast.packedGroup 6 0x47346984915a39a1d0438f8be891ab16bc44c489f912e31a4057889f113122a6a698742913f227c6aa8cc51a962dac2ae82330bd616cc8e291cd1a9d227e533853b0b5e227c6668a1f1ac206d49fb93d70a06109c2ca8a811f9d227e2d7889f13fe06d445985b3239a4714664489f8a7616bc9eb8427238a22a4281889f25a64fdc2d991cd1ab5227e50a8a19113e17a2454c5af115206d496985950b66121c8e684d5192a356a454c85b1431229630f946a912f16ac44c40af9a52225c05788a511aa22a438b8a97200e257c70b82c914bd23564528c6913f634fc46a8b3f156a25c41bb814105120e6246ac899015e229463489fb0a7645c42ac85ab0b5e2454a3a88d4922b24ac49a89152c920514ad949fb815e225c4528717248e22a60019030914b02bc44c85af18d2229445448d593ae2854ac493551229229644c80af112e45c445285af05322134a1980ad25ad22961af884d0342101a44bc0af113212bc4528d2b18ce34bc46a8b3b112e16bc50748979126225ca0286610b6634c496988ed25da0124142853691ab330444c8c671a5616bc2d58a0f1a5a06d446a9227026a46f45ef48a5815e22644fd88a50b5e22a64548b3f165a284a454ca1d0a7622a250ec5af1421229655188a51aa6331461c8ab4914b2ae44528ccb164a2fb41ed85af26962872592d1b90ab214ec2a98a1b826a46f2452c53b1152229429d85af06fa271c4ff8ba92cba1be48a8868d090e286c16b8686914b14ec454853b17fa229255ccd69198e30e455c4aa38b562a8c6628b6b1a9655d45f183db23612a8e29d8d4c915322a496949fb98d631c462b853b15462c946a881450b5e27ea6a8d64d0aa52a8e29d8d4d18722a8a6a6c2992cb12ff68dc8bfd23792166379862c815f02bc6a346f98c162b9437c868d10b102be0578d451a9a4e1c34688ae9a9b4d9c5f04b6b8b5e284a49ec71f248d22962d789ea82ef229463785ab267d02be694889902ee02bc6a68d551aa24d9c5f190491ef22cfc140893c9503025424384d4927b0dfc2d583a526be352a057c89902ee31a469f893d1afa35e47bc8281199a02bcb0d8bee815f0df41ed9151244e4cd416b81b5157e287c057831c927b24f4835872c927b24f4394872d269a418249ecc69113205dc69f8b6b127a1c7c29d963c927b41243468ba90dba0d0449e8b7b29062a02824cb9f157b4124394493d8d1a1b741a0872d157a3de482d828105ae0c642d5893c957b55d455e4b6ba6ce2daa5cfca770a9e1cb25b5c5ab17ca1cb20bbc1771aaa2dac5cf8a3a96d72dac3934177913234fc63481772cca598c6b986bf2cc1598e2d596630e5a2e5c53b87290a9e4122b31c72d0aba50e46ad87b72cc606d450a566598d205dc9768281055e35f4666961bac36598638f853b0e8216bc2d992d3143d586e3468ba90dba2afc1a0961b063e287c04a9575036a40545a5563d8e8216cc2d792d3142105de29d81772c7a5984666870f20d61c9ab30d15105ae4d9ca748d72ac7b2fa4adf86bf090e39962c785b3215905de29d860917c20df40bb48999cca19a444c53c5a5ea58f4a494e659cca346a99ec48d23c9399644c8e651a6e0abc42d8d309ccb226432f9660942f1bec9f648999a36399444c91371a5122ae4558d2c9133399444c8a171a661e7c47686611add399644c8d2f1ace3534246853b1ad2457c2d988e511f6359250bca171a3531be005871f2789285e694889918de285c21d90131cca35e250bcd67142e35aa7f0d199080d285e6b48d4d091a14ec8ac81b1036a285c2d68d590aba4cf4a2b8fe1026a089404a81fe98df31bc89b8c6cacc722cc2d992509ccb39949b856619a7e10ecb2fc8ed1a812266b3086611132346ab2cc3a717fa56aa44cd6612cb234d444c8c672cbe40c4660565f9a56597c69690810d1a46bab2fc5ad28f6283c4b681b50456489c0f18bdf026a04f48de8b3aacb334fc21d965f2cc2596469f5031801640c2b30c66b27eb1c749fa565f91da353ab2ecba917ba163ab2dca670e4d4cfe5f3933f1ab1596621d964d27ad595e0a28554acab0abc69856538b1634eab28c2ed11865532468c0b911a20154aa5564fa8c604041b8564d8ab245c2b25cd370e6a35aab24c935051225d23e9c00b0fa553f6a7e8d36ac8f053c57556458d7e523a575c00b15d5590e21d8cc09327002c14989930c465812b20c26301b558fe5e18682ac7b188ca5952518d7e42b216fc041060a09b404e925105bd58ee390846ea5cf002c0ab92e6825b04b40ba563983f2272ab1bc40b088158d612c8402ac6708942f75631854a0c7ab17d0ef213618fc882562da36658ae0d08402ac533b3477585e51dcd589e26d845eac4b161c25256238b0e06f2b10c0b503fd587e3478b7aac3b1a345d4561b815e0c7ab0cc0bf00e95246a488fe4ac2f182421c862aac2b0a049765613a7862b025cac2c5172958463418689067a53325dcd15717715316a629404975b1a3c55b86da95bf2eb456f560f8b5616725dacbb516e95836b068f4f01f63d12b06c0ed01de432249ec93d2535582e04d8f0ea287137c27584e522853cd61808f34ac1341ac6795537822a54dab03c6911b91484e03384e92425581638396038a8e151401956018e8617721a8c3f506a154de1089536aaa71864aa995baa06b40d47c88636abff) (ReplayFast.packedGroup 6 0xaf41dc46f98df2315c8e7870b0e4e15846ec46f98e3a1be415e837f07714a8e14f805b074d1c3e393870f184230748118c069b4716942d58da299cb140c3704aeb92f62baa37cc7290dde1bc4387870b1526308437c8c1c991738246458ce527e62b6a575c9ff005a2baa94ece051c1a2b5c41c8c86a51b1c7455c5247ac8e46ca856c4f109e642b2921c29f26592aa65548ce4a453306c2ae8c06a42b0d24ae0520b84b206ba904c35f26e53a563878c229a9b1a4474a4bc586ea2f125a9cb531c3d2a7e110874490b3162ca2c42e7839a35320e5c02f0036284c42c82e7039603924b4c969153d37d66fa8c80a37f33843934df5981a37d456893f319bd338638691be995338542db8e2096032c0465488391d1d058e0b183a098b3338414f829318b133861cf83a702ae25ea62cd2e712f60e82554caa918b220e467051f1870246447fbcff707a1173e1c185cea37f1c3c60f4367813646fa19bc367066d36366c68318a39b06c40f351c585423fb2599c103166546fe09f8f0ea343057478750e18ac2373a85ac4331b6d32b641c8caca14710cc6dd506b96da1812096c953025941860688370a093525c95286c5094940fe6d0815aa063037c0964ffb870e472a7cec2a3052a00ca7a6c0cf01c614ca7a1d46d248539c60b883b69bc306a40d5808127c536ce5f591be9b1b2ccc18d45298a52148c0724d5b81a203841314d55a35636820bbc71f02ed35466d98ac71b6a1a7c30791cb0cea0b7463c4d4f9ba215944d04d4d9686168a69ec27d0d0d2c265368b09013636ea2dec0cd0b7906167f181851dcd34be034830e9a5704fc8074cf582460752667d00709fe4e1a1c5c38b28d10a5e1bf91bd052e0e7a665c25b239133261c0839f053e0f4c8d98cc58246056a455c8ab1a3132660bf92a6992b0fa45ab4c939af220e455f4c7598ae351a635c4a30d05319e69d85b71a79315e8e7800326ce2fc2361c0e12a891b0636086c301c92f266338bc918ce333c62b4c6798ea0f6c64c8bf084f709ec17d43c1a0aa0f0261cc23325712ff62ea874497c71ac49f692570dfe1becb1f83d297bb53543a14bb9825a0eda4afd1af0e2e535406f895e96db0344070825c965f002c3a14251838a0d5a121c2510486460c00581c907a9285e3e9868a8d6f1adc50b84b309623d2250bd0e1096e3d3235bcf4f21ea12d487141778b9a1d12001c00302ee4f0c81886b71a51173e53283a4866f16a49e184051f6a090c35d833726da1d1c37d84f11bc23fea19bc745165e1d0a188d62d27860e046379397233e0e7c97e8401080646cc1888b6d04e60cdc1228255029e47c401982f70946173a0f4c36b142d05de0bb866903d205dc69b865f2ca92dae08080b69697026c79841e983d219a40bb400b80164b125a2c00b2c092d0e0059602967f002cb094b3b801657ba148c00b05212c960058f9c8b9f002c2e74ac18016570a55cc00b15812ad60058c929123002c4484aa38016363253dc00b14f52a5e00593229503002c9664a5f8016482a50ec00b2341186e005861a942f002c94e4a158016530a509c00b287d0d5e00583569423002c904436580160d924ffc00b29711aee00586ba93f7002c99249eb8016428a120c00b0481271e0058f4292f7002c9514521801614824b8c00b2429225e005930490b3002ca05484780164a32412c00b207d12b60058824852f002c14b40e580160392019c00b006507a60bb84ad14ce07a46a344ad82ee19a44234497859e1baa0f4d1c510b635020bbcd29198635140bb8859112e1adc5088d3d046624d42818511167a05149b28d1b2c9a07a404a85eb0aae4cec2d98427200e13545f1849d092e126425649358bda2f7436d4915951e155a42cc6b7000634fc8d9813522e246442ac828110b2154a44bc1770d6e25c42d58d3f112e51ec68d843b122a1bcc738862e922b15442aa8cf5028a04fc49a48978006225ca3d8d1b2b4a24524b8c5ab1a361adc0018d3f0e2e10ecabb417782ee351248ac2ed2c8a4bc45f48977190a2d120bbc6b70b5a16bc69f85a922e2156468d843b02ee4f5c6a548d5887625aa44fc38125bd21ee3e990108d6f1adc423c0030b5634fc68d889710f610ec42348998466515a057cd7d1a4a592c0578d60912f346c89b8d4290f7351c8248b3c908f597c1c0871d0d921afc30f8b690caa0b148c84003800619a4423437d8d62285c9f040038006169c1be48799fda15f21bec84706fa1c5c39885591a3635140bb8d3c908f0df435bd4511a8d0df62d2800282ef4dd45ee9080815f144489a4003800619a405740039a5222644b880af000635548e28d4f0d6e4e1c8ab8be28007235444b8899015e227c4fd887b0006284c44c80af113e27ec43d88d5112e000c29d89ff122a271c9b189d6800724f40bb8abf143e35845f781b50abe0df44bd800310f235e2001c00b127a000c358882912560e7c1d08155029e52e43e98273292505de0bb88470a7624568ab891492571bfc9f6491593d64b4c35885b3238a2452423c84718de24aa509cd6b157e2d2ca7e82892b6527fe5a1933a90f721ec6398c6f177127ee0579445113d27ae4f590b525a527ae96985b3238a47345f48d6f06fa1c3c914492ba2ae27aa44fc899015e227c66085af141e24ac4b8c5ab14cd24ae69b85ab1a5a08cc2f585b3238a)))) (q (q (ReplayFast.packedGroup 6 0x9d45b289a29c0b099c578895704ea15f4ad592a121592bc6b1a826708ba21541d3839f0dfe09d46e98e052b562ae457850ad9ee238fa702c2750af6199c7028d4284cf0fcc1c882750542099a578caf11c7d32de53c8cb72696399a133cf7104cd3386017801f02b51be696b83a684eb09d43928ce111d23dc437c94af237d3f8606780df04bd33867f082750e4a42b422e86f905a633849b9965aa15b0b447f0cfe108ba09d439290ad04b2299c9df4447888e4a82856c2751fc258d41cf86ff08ba1c94533857b035a4d0455c94d6968b4a0c1c08b449fc30a8413a8f718e4a1be43354a1d943a1e7432a4f0186fe1c841dc4d5f874e05548c881bf2c620c6405980cf1ee12da6325841d231e2da2633cc671a7657d46b14d57800634e46b68d271802355a5f6cbed1abd3b662ff857c9c8b00e401b8f0e9aff0e9c02692d69ae34f9c2d14c9185a63f841d34a0994124f048f18ee68ce3440487a8671215d31c66388ee708ee3b8a638c47b1e010ace135828f056530d62968bc095c33b646a2493d9c8a3892387c703084909f6955931d0d3909d613e82750ab223a48dc95ab0e1e1cc48b88719186a1b2c168893d1ae23fa4776818912dd24f649e8d7f1dd924f6348869f1c6d09d613a8d47127a09d42c08e230cb631c249ec27515c24a3449e885495c3160433582a123ee4b5c00f805b009a11ac50ad40f21c909d63308ae1142a42b476c866704ea332469f8c692a722aca570ca15215a19843338c0919922b848118c1d192238ac71983e9266d2b8666490f6942b3d0c8828a15215a19843338275204638ac570958f1921441650a90ad21ef31f433082751ba2563c5664ad199020b7456850ad9a8a375433390231c5d3d0e33380029d47410c4d38e27045a2932638cdd7204638c213ed63504f922b616e8ad884fb354c13e88ad1a8e31c46f79023299d31c6721857b14ce144c87e8f43220a1a4432d8e0f20463a82456c57b14ce1c7463890fd115a23f455c48ad9c86144c4568ab898e342b463843118a1a371a13ec57b14ce19ac711831104fa43f47138e430a26351a13ec52d18e206fc07184ed09e609f487b91050ce242c26bfc48108f643a457d90f29aa750fc7514c71abce3ccc2034bed98e235fc5f68c951aa539169f88e44a7834f042388ee0a87f58ac9e34da3959e37a4a9c8c7e84cf368c5bd4059873e0e8402c8266a8170ce43674f7d8492100a711d5c52815368e6778e231b45374e7be8dd29c4738fc7118ea2a82b439443382d11e52503e774847521dd3a8e92295aa9c47350c33393c71c0b19842bc81a1080e0d047118ea31d2e585c7024e23a55e388a71ec52d1e52130c2124da396ca33bc4d18e3e9af3016cadb802f02b50aa67038d7905523afc74c42a99d6629e470389bf027e0aa465b8557147e10cc6d149a39c7a268c6a153e7a55610924d1c9a31c46144cae78225281d0a969d482a512af255c1d3530591da39ea13ac35f109a227c14c827525ad3afe21c8c178aa21bcc31549a3934656ac8b887310dfe1c641d086cb220a305c75f8d7a982f01640ad802f08d643bc33382d108a24c124d1cdd30b5630243878667089638b42ff879f080e0b4c77093e71345302622e8bbfa37a0dfc38d8bbf0242364a5edd2412a7a492a5e5d4310e510d665ed80b306b127c619f874287972f2c4f78bbb1812305c0da83ca92bb2574a1f872892bb4d9c4f8895d0e5127c62d6922892bb1bc44f894152116301a0dfc1bf10ae0a949d4839f02aa2572a22cce10e5150fe37c8ce0a4534d9c914872ca86715ec84d4a7b8c561bcc2aa43a5aa0e03920dfc2a5074a06fc3819448837f0a9442b83a514f61c0c1534163837e058a7fac4352c853ef69a7882529c6039229ecff523ca3ef4197853ca7fb1bfc45450e181ea01d2662d0e11a7d302e426889f05320d8c96f85ab02aa0c7c5ed80b292bb111c4bd42a9870246448d983d305523312489c9132b3a25725edc0cf06d254b418c4b599816303c60b8b5918112f5e5eb8bda9aab3a5c74793eb1d3534ce70293fd1bf927966fe8d8b274e34ca4cacd5502b5248e49189e51329502e365910492c30d8c4b053fda7d638229f1c46905a94f560018d38a77f1be48df53b781f232629bfc17925fa3b3c06682192c4126c657093f31921258618c831f08d252f248ec91d1362258468052478702491a0e5c02703951ef607487bca5a303e4968400181e200026b6c0031ad94db60d081f902b94d7eabf8684a6ab0194ab047bb80ca1eea9a6c06726fd4cfe07693b6a65b13f4aa44bbf86fe2efa08dc20d0235149e06f8526a64b11e49df5323868256622e1c2090b851e060c78780996b03dc65a41b3841206ca6a7cd4f1c714b4626d92d0a537022ca54406ba78601aa56fcadf2535284e9e18a12923b281c48e823514b14c169fe8ee88abb290c2ae8a2e92af016c96b470f9d9e51dc3df456598fa15944ab46f98df255d432d8c570e1e15849b38c06815302a49ea52e7887210d46c152d3886a362a13ac053009a09d416a52cd863e0c74962c35505f94a768ae8e9580b6114a745c439086a25fa37cc65b0df13a0e8ae94788df3197c37c4ca5a6ce2f9263bc439086a31da37cd2a70df130ee94e8c1295fb2bf47418c3b1d1620e465246f98df23a5439446f98df24a9e1bf870b8e42) (q (ReplayFast.packedGroup 6 0x98476789cb128626fc33086cb0ad24134895892712421a444b249bf926225644a78aad137d503e1828ac2a4072994133805924060e7406f80cd0cc24d6a9e0c6690b05418663d8da72b5a3362789c93d21b525de071906086b7099c130835b25be0a64426838112d62ffc96b8957054a007c029831d063e0ba41b0857d1d9e272c4bb8c750cc2251a4bbc2611396250c4bb846b141215a49e085a70a5925de3308977287235d67898ef497ff0a6432f896092d732b49ca8107063d0d6e4b5829f17fe35d41d0815b0246169c02c857d282a0f4c330829f02b600bc13382611a7a15a41ad9277281d50564b5829f17fe35d41d0815b02460f4c133896b053e2ffc6ba80590b4e09841689414a8932f2481c89469aeb0e044bd957d237d2ffe5ff866917fe25ac14f82930a5a15f43308d7512f600cc23583a102460f4c1adc56905420a7c149835b04ce3fd4a1fcbc921b13fd61688bc09aeb00bc0ad95a9074132fe6638cbf1fea18ba69ec46f271e4adc0718d3c97ff25ac150826717fe50e42c2826105a2272c16782c512892ffe5ff87be97e336046ba89c917e14cce9998682928b3ac4a488944a82b50e42c1940f9396250c9e053f181be03341b853e783a20f4a9e3d45b07a525ae1338261074e0e7c8c887050dfe1c0c96b8957009a552c4b596110cd231d42c294391d9e1d7c4e58943221e4b9e77a8475222d25ae4ab954b074e4b5c026826723220984767857d0ad2272c4a1910f209a24749e085a70a5a4b9c4b59122a783174c7379128a6b70dc4a804f0188da515478053058a5a28224d7c9bf135e25644dd898926b624c297bc6bd0aa549363628746a3c7478c6fc505d961e41744e052459c62478e9768e38a37f1c0c7f3897aa277571489d8f3b1cee42046dc513b9d5e3de474e4f3b9ef218c479d92ed087637f26f8cf791add29a65349055035936c673c8df12b4a36c287bc38107a20f4c17892fd14d206b285acdc9061a29fa7f7cfef2a5d22fe45f88e2a15b0bd4342505d9b8e382c89d8a7c9ffb155c6eb4db58ba636d27f7c6230d0e463c3694fe789361a226a6c68f1a993f6e6f78daf1cee569473f4deba5da26ea6efc2d1139536d668e91029af737dc99d8e589aef29cc4de8e0128ea39825acc43b1c152d5e5ac8deb16ae377a6b7ccb71d4135662e982229a9732a471d455f94fa382c73589c10abe3a2268ed24d1c8d32ee5878eaf1976314c41c8eb4995b4c5c041804d074d31e66b78d77284a35ea563cc7917f636d456388391b7530066a58d2d1ab2300468e4ca3aa623f6a582ccad16092bde61b8ca31ce62bdc97b8e78995b32b46214ddba16a37da6d4cde9086636a2561c43508722b0a6d1cda32609361e21a84391b0d368e32b90231b4532b674f8cad1d2d223e6ed888f14653ebe04680930192035caa284d4996f29ac72d8caf147e3112627ccb7189d3eb632682d49e4b3f8c86b83ab21313c4e891847f221d3c2630c8b249da73b4c779cef308ea11fc88a4ed3a21a3bbc23c910892e73fbc2b1856d147925be78a8f131f59219e0178450880f24cc7f34267a78e101c133815302ae46648e48082880f099c2d68267268a15f413388670e621bfc1d095ab059e07e4203486784ce16bc1338faf0b5a50e443392a312e614b44bc8635234a113422e83a70f7e104c856896f03b20fcc76989831e123ff401d8f2503f24172856c86704ce3ebc22e91a50f7e58e41d3486790ce0a849504faf82a653d2648cc57015d219e13385af10cd02be29680ae90cf25cc13385ad0a5a4d14474886704ce16b429685a90006319c2e991471ac2315c648845c9ac335f469285111ac125e62d7844a92e725cc13385af0cca112a4b9c267268a16b42be866512e6099c2d68add0ad2420c334865f03f246f4a0a8c7492e7099c1d381f9210525ae4bc896b0a2225ca779cef108e23bca638d3a1136b517c1db498798e243da4c1c987136a143c4c14f018ebe478a6a9d0ad1da9324633582c51e01261e2868513130d099e1338c9105a2099a50ec09309362baa4bec53501ae13cc4148aea8d17426c0c48fd286b7112c2288415105200bc3118689067a0d6a2e7c75f263a258c341426784ce10021adc2f502b646ca133cd5304ce0db41af82cf08ba173c4ab839f23220e9caa586ff0e06518496b801f0d160d6c33595ab10ab15f42ff840286b721541ad836b06da19842c08c7517820b244bb8a1d0b56531a345c75f107a1a2a4bbd5f71f5e297c3e2494792f225dc4be8695128d354e9b5840104ce490c922839f0e060e141c1919106be51849df928d08ba21544bd8d5318ea19aca1f9635237e2f043af86490d154efeaa589c725494a364e38688942f14c42798a5f01ae285a8f1d31d0d1546fe2968faf1051355e6ab8c6710be1cf289cd14b1b8e382c66b8e88a20b007c2354955894616c24a3c955128e53b44be50f7a1de44e477450ada12a11e484c50879f02126ca924685aabe1a12842c33d05e91a1e342868701261f4a7f3d199074d3dc602d903e9da73b4c8438479210938162258a0884cf4dac1334d7f899a112a5c1d0631e720c148444b65a6ba319c86d8fe707564272578d31d0849268e1688d7e8553381c2198dc284eb2e0c71f426784ea099c22e8af116ca255c70289a3254221547b8866b189e4a3415449a395e2) (ReplayFast.packedGroup 6 0x3d6c85b83051561176e29689550bb62664ae389e518764cd4af08c82933f1b2c5708ab320fe42ec1828f5e933325542ad85db95fa361c2ed8f5711da443480984b31b79255683e8f5d2172503c887483f888e0e7c334852d04ce0e0c1b983a7026a199c22581d506b615640d189270c8a058c42185b112aa3b4c6a18ae1156620fc99a8c6c907f2b9441f49558e061c143af8d7108d5210e4218bc8924f19842234915a1ae144c57b483f922a30ea0eac44706b607542a28669123d1c0637d93328a8b0e9c1cf81550e0a1bfc381892683ab111c1ad86690cc207544cc8293053e27fc048802701aa3fba0eac44703aa198441f8667089600c43118f010e02151414084470cd214b433086670896099c4aa8ff514e92556440886d8c624bb46e04701888e0754ad545dba14a361c4768daa83ab20fc223866708960d6c133886d13320a4c14f8a2d13fe009c06980d70bb6119c38086610cd20752436c44706b620fc333844b04ce00c4017801f0c46255405c886d0cc23c040ea85458946151421241d5850214b40ea899f12ae29d66338d6d17ce46dc663499f8a5a1564440899f1da64bb40d181a51e2229d24cfcbed15a2358a440c62d0dda2202436c267107e007c223866712aa188c1ad8559074e0e7c09a87050dfe259443686611c5633ac6bd94251ada29b4a088e7890db199c330886d0c56267c5478dc11b622b4475f8f651b212b4663393751a4d267e3158a8f284a20ec9b88d88907f111c333826717922a0c330883e93330e9c1cf814f02aa1c0c1c1952f00652556311803112aa4cca41cc95d2b8a3ab468783fb1895111e22382a10502099c63a899f138a20e44cc85a7189e35bca0b8def1c1e30546f28c9519112666223829310720bec4cf8267138a0a8463a844b0af6299c88789992171285e4d189bfa5da228c7524839933e20e4223829f05260d6c4df8a1d2666188c4ff85a710ee23f4444890d192a23ca4dfc99f1072111c14f82a105260a041ad89bf0c0e188c4ff862d1201267e4cf8838937f0a7c14993332a5e2554575495785a23b4a41cc267088e0a8463a8293050220e44e2895719760bec4df85a71be2313a4dfc44b0a5a452c88690b713330aa44d18b5715a1255e1338839138a111c1508c7506b6247c225852d0af644e4891910d1346506241cc267088e0a8463a828106b6257441c891f0af614b42258ca5221e448c47f8ddb0a2636a248fc29f05420a4c50e89570e061bec31183a1123e3ebc4ff49578d1242143414839950652dc4cc8f3e888f15ec1cf83830e061bfc1b9870506b60e9c0aa813504ce111c3328c75133e271450b82fb0c9a26fc2d38c4f12ae4f2456f8be51e7e156c41c8ca6937f112c05c8b5720ee3d5c88789bf21652d5e21984391b71285e13389c518ea05540a79333124e25944e38d6f1346299c88749a3886a10e46c7499f8cbe50c46528726888f15ec1cf83830e061bfc1b9870506b60e9c0aa814f026a099c4cf89c51346250c65d82fb155a285c2d3865b088e313cae286cb13fe42ec43182dd11112ab65f78d81192631ca4d1c267138a31d44d18cbb05f6193450b85a7189e408c6b74a178a5a02e48a5907b22463d6c85b89bf860a2b7a4d1c26718ea27144938965089614b405c8d6f227241ec8918f5b221a2b7c18386e1151d267e4ae8927128631d46528920932320e474c4965ac22024c2518aea92af32bc99a8b068c9b193456c4947a29635824a1d54b138e5842493ca1d2c21248647f872721aa403c6fd48ffabb63afc86a8d90911742d458848818e7a18b43048ca890db1bcc304855310772d5c70146b7845a08ac682464581be03349ad435b93460d6a2b6cae121b90d6e664826710da0d6c14c82a52b5631d44408943138a15b441d435b90da0d6c1d086ff0e620d6c1d0886d04ce5614a37888a86b721b4133835b0cce0a844ab86650cb6552c4ae86cb138a5714474912a86b73384133886d06b656dc32286610cd256ac90182810d6e18044e585ab133e18c474589468d6f338423595b7178251245b692010b4a16ac25286b68c8b0d6c322860104ce21b476789cb1117250c440c8e921b119367039335191119161338c7519c221b45e0888116da4d84133893b0cd645ac322864b0c9a0a7c81f488190da099c63a8ecf1396250c4748d7490db0d6c43685ff109a0a6496b801f12ae2ffc133835b0b021984767846b289221fe2fe8a0890db0d6c2ff886c8d6f1adc68d486d84ce0d6c43683a707420a841c285810cd21efc33094490f7e419c4a185590b5628b42d29503133e3c4475f891690db16043338d7906b616ac2c086690b020d6c3308ecf0cce099c2ac9449108640e42fe886d220a2822436c13525ae0a044cf862d25da1bcc2a9899090872a0c41fc9690c1218ac9d3843918ee2fcc1ed8cd090771cb44e248358d6e20ce8308a2a9063448c77a8479222d193663a82d50cd6193450445d9a98e14c407182f5142d0d6e133826106b603249418cad106254ec9a080d701a609842ec8833207223fc436888110fe222a419c833107e210c41a8c95107520c69a0808d011e419c4a18f1110610d6e133835b12ba248496f86ff070215f43988926924333241ad857d12420e8437f82670e6225744934921abe6099c4ae89210cd2249ea1c90d91c825602490c26712ba))) (q (ReplayFast.packedGroup 6 0x594add8469084e46340708d5b09fe4b2c49e889d260e38844768e1e911f223c63f493d83460b541a0889d127a2d9453a88ed17d124f649386dd1279249e77b911908f2449244eca8311da25a23d6c1d505320104ad5826706b6075414c884d25be010433487c724861eb433083590a5a112c1c181a312ca3b4c493889d08122baa4b2c46d01c60344ac382fd0639255677c911308fe449a493c6cb0a5a3b4c570907f1df2449c88d803b26491f1e2bc95aa8f5b0d6c92181d500823c7c57586610eab112c3aa41658e061c1434081650da51d5696f87030e0a16c42518af10d050d6654184471792585c4b4404186b216ac02043cb9c161a44707404186b2075496f838305320d6c020836318162a9c18f82e90cbe1674a80428d9966343c8a88c4a80830754426813506b6099c2258c750f8e0f2c4ae883b0cd64b7c1c1884d0532490c0be83910c72249c83b82ff06aa548c17e8f5721660104136828d0f5a1d543d9875d27f24b9485082c71ddd0f2e133835b03aa0a64426813518ea1f1c22592df24863c7c575866b124e04d463a87c708961c0c382836107961f1420d849f05a614c47694927863e16748908fad1da50f2e2259087079520e6a92831886b30754426813506b60d642d38cf5107231d44aa8927154e0a641b192431e3e2bac05492df0706213450e882905d21abc54082bf05aa067c0ca8d5892ab099c3e3483983aa0d6413385a7109a04d463a87c71072249e4ae88a38af6299c2e98d1d225120e6133835b03aa0a64426924306b24b7c78f8aeb01521c0c3828a1d105225f41e5918d09a60c7c09a8c750f8e0b4c533857b10611f1e54184470c9a4f221acc35b03aa0a6496f8383109a099c92187c712ba0d644e2844b18ea14b441c883b93462d5c6fc4839a21a44e48a581a127fe411a3e3c1d505321f1c1b18aa7063e197c2ce93e28f8f0d6c92181d51e3e1f1c5754163ab76038427f81630b451f1e96f87030b62128c34187050532112c1e5d32d084907561e586690cca07542d581d5107220ec2d28c751ade1f1c2b094369077099c1ad8839248602e44218c7508962f2c4d188ed1eae36fc585809b14e520e632f83ca8bb3228c71f43cb83aa16ac1e545899ef218c43168c79087218246fe43cb86b6099c92180b90796199c15083a7073e053c38286ff0e060e0c4a1895d05f6271432d86cb2b8a3d7c85d907f27660c148ea8b0a87970d6c0ea9243079620e42c485792b561cc414982d10b4a112c1338ceb04ce2a0c2ec8c4714da32c49a58e5c8bb31c2437f826715061cec41d868d0bb229c46aa8b01159235422ecc6ff0742053c37d85791e021a1c85682d7019e45442ec8bc118d924866578e9d1a163a846cb8e92907730fca128c42907319842c4cc75079607542d287c70b1220e454d8ea09073435465b47c7990228d46fd8ddd147e30322c4c5611c610f2e133883b079616243e395ab05023cea3e3c95d2b8a271441c91d51d66383c89b8dc88b130f2c41d835b2486112c3e395ab0e620a0414986fd0df616247808aeb084a121c318862d151e18246a090a51b1119364e28561088d0f2e13383cb0cc225744e28c7513462e941d3839f026a0dcc53d864c90770d6c0ea85790f8f1f1c1e5866a8f8f31d44ae89a3202638fa223c7c71cda0f7c1f18bba879707543308c75088e16941e545db8e0a1bfc4b243cb8502176c31686f50796158439a8630888f099c223866118ea0d6c30f9243074e0e7c09a870506e61bfc4b2883b0796158447fc735107f1af42aa43cb84ce0f2c133960918fa4d9c9138de5036a28f241dc44b18ea24844e289a3221d111e1ad81d50af231d42ac84470502176e47f89a30c61111e1ad81d50af231d42ac83a7026a24844d18ffc83ab111c3348267088e0754333866110762a0c4cf84470cce075441d8b0504ce2a0c2ed89270cc21b2c41f945d0b4e2bdc2898df50ab644ac2f48a711a9a16dc74d483f874e0e7c09a87050dfe169c13d8af70a261b6c6fa8a710ab64cea41dc1d5088e099c2ed86610d9620ec5e48ae1107e0a044aa483f873e2acc83f87050dfe169c13d8bed1c9a42ea41dc267088e176c0ea8661107e0a042d3883a907f0e9c1cf813506e6169c41f843914f5249e22381d504ce19843338927150626644cfcd651ace4cdc6b64999888e199c0ea8927160a176c33086cb0ab2267ca2e85a71331267e223866703aa249c58285db0cc21b2c2ac839f0e0a1bfc2d3827b13332bdc28985e90db62d4c6a68e9a924f075422382670bb6198436589270502169c2e9883b179222066338ae1225920ee9768969110220ec8118ea6924f111c0ea82670bb619842ac83a7073e04d41b985a7107e3afc99d8d3a907f30ec1e58c8b1552228469945db888e199c0ea82670896176c140945d107e19a4330852d0d96210c4938b0515ee37d45638cd70a222b848934927924e25567bc8c78924f18b4976860b14de39ec4f293691b7920fe2238669088e15640ea85db145a0a04333826712aa249c365883f160a38ac71694250d1e2c247af483f8d962554296844b107e2b8463c91272226182c55b8d1a92ab2f24541883f8c5a182c3188ebf25a5176e223866708960754133835b074e0e7c0aa870506e61bfc05c827b0cd214b441f86610d96210c4cf85db160a2bdc289907b2246) (q (ReplayFast.packedGroup 6 0x198423644078046099c203854d92ba27142d488a289330a84aa544078082107c011836509fa1924add43658126106c62c428d995e3a846228991160d05ce2ab854d0aa1010602085af00450106020866902e506b662c918f01aa1b520b9c0410cce06b4011817324864ba4382870307060e14225842506ca463c04880d50d121b420b9c0410cce008c4bc80410cce19840dd8cad0d9614b413381ad0d1a008c0b9857d073e2f041408bc9032a0a3464d886c8377033c06886d282e71c1438181ba8083099c011804125d21c0ca9581ad070605cc999895d138a3fb48e28c7512f212621adc631124106ee212952f18b105ce01180411fda471403ec9790375010603e92df05320e0c0208aa70d722582020c07d053215fc4b58267287205cc296943f089620c432d804082e74ea4203407d804615fc0b9807c85cf188c99941738dc61994a1c844b18ea2f041ad8cad074e0e7c06780cd02a21c1437f94cd02e60b9a280c33906e101f613380230afe06b4a1c852d287e14041688cad074e0e7c06480cf00fa51b40a887050e060e0c62c82f5251a1092280c267178220c422591a5254618cc2269453082e2714150895d073e1bfc4a14421908223ca0d6c023035a4ba437f85010e6214040d6855900464714a9586691fda054c0498c59082a108400f84f90cfa198416886d30d96033c25180b51f8608942b089651802319c2f545618a5a099c5048bc88a03008c0d68fed02a647140498c59082a13e42bd835b0a5e431c04081ae89331b8c4ab41bb8a5a31d41688a08835b06b4011809318b200c4aa18aa703762132203cc3518e906ee14c8f8103fa0c72054c0a903750d6e7fa8c74835b008c0498c59003e15f49bf8031035a10541338569287e0b9e0b186e30a5906b634082fa82c7099c5e09395080e0b4c16582d11d62524479b8a8c81532f341f48bbd18b5008e05485ab004501be706943b1c11008e0b180a900464a0c1ad92470062464444f83812486126406f94d905ce06b403791f0893300bc1c085a727cd06b60d6872f0af506b6011928306b6491c44f80a902c60e048d991d922ba13542bd86692bed058e054802325060d6c923802f113e0e049218a1d093247c406f93e6815302a40d6816286b3347c55d830d143106b6011838125060d6c923841d005e192c0d68f290ac216949f341ad8af21c8a0b1c35b0152058c3348023162a46449419247005e46cc1c0865f05a20d640d685010ac353644f041ad8c0255940d64359889604d42ac85fd0ac1058e1ad8023162a112c054919105024a0c923826705a2058c2bc86610e621bf437d8425037e2f04a6384ed2562036a0dfc1d506b206566b28d691ada2f9c9f58cc682c7008c8c882d106b62c5422580a9113e490c1409283248e00bc01891b30702099c3358195037e058ca638501a6ee0f4a0dfcc57157e287c6928ccd242a35f20cac1350ab217f422581951412315c2808d80815302a4334802325060d6c92383810152197c58a82672366464414082d1037e1c8c20e41bf826a15b4225857b037e2f022b6c56d17e214045f294f926ce4bb46b9456d9a6234dc4e48bde8ac306545048bf10a0343546b587350aad06562258a09032906fe6d98beb01b5065669b915717bd02a61ad8023015206fc0ca435986b218c20dfc26723222c54941924707020b440df841d0e5e11b406880e12c8106fe296844b236604d48c88281037e2f040ea828d0de6155469f8359a5da10ec6c4428d997e18b46b28d691ada4fac5f341d59a6234d49ea8cc127d62f7a0dfd1b3026a464414085590a5a112c0df8a090aa61bcc3168d3e837f14b42258a091156330450793f71a590656054835b00462c54921919105024a0c923802f070216c4391899312ba44ea0b2c6311d3902a6330802325060d6c9238b15248600bc01891910702112c296857b14ce02a40b1c2d116d22f02054c44b192101be16890f680470d6c92181d525be0a6442687050e0604d401186650cb6215c9d48667037e20e45758427082a104c16b84690152447cadd806f0d1a13cc06880e109fe33d4ac3831f25960b4c133804102ca058c5f0901921b6594c7b3416384ce249cb0481630ac2390c1468c2527d6391a0b2c267008205942ab8d3723ae34e20b2c9270aae058e60390191ece162c6e540a9a4860a640df883925be0e0c37f8705258a357a037c163223d01064e28bc90c9a50da011c35b03aa0a6413380410cd21f1c3d680a90b4e059449e86cb00460d642b6826725be21341ac86cb07060a640378195033e0b4c18c82fd01be038c2ea85351ba6412c32b90dc832b0d646e985d32c820384afb846d1de6249c8098b53032a156c73c4195990237a46fd8ddd192a3032037c6cb04ce44ac037819f032a0b4c16594911d622f5a037d64101c257dc23688308047075496f80410cd2059449e86cb06b6490c3d68f1f15d6213414c87c70b4e33d405482670342068c0cb935d04460d6444083590d960e0c3818705004601bc794846d12aa038c17e831906823c4c447850121a1223e6a68a711ce632ac6208c951d35140621c92af111d008e4b28415099a134c280802292cb38f4769493d8cc2010244ec1b51f9d05961ad924303aa1eb478f8aeb109a4b7c14c80410f8e169c05482670cd21c0c50e8fe712fa20a4174868d0cc2) (ReplayFast.packedGroup 6 0x1f1245fc8bf1a150bd61fc884f154a0f6c54e427f893209fca3c9453082a0bd246aca0b19b21adc95c48bf9a1e3364ad28ce28f8b25641ed894e8d5b1ab4498402b805655d43e2402b8056196c01594af288922b62988a08802f457400b48a58e0a1bfcb0885a527121d12451c4a52712493243cc9c705eb0bd4363911e90ef05dc35d46278c4e3f12316c9b507a50d6631686310dea18247428c7706b1177673885dc8ee700cc2518aa28e031a1c04887d318d600ca020c37d0526008c13393ed0e0221dc37d802f05ce127ca4987bf0ee64c6498d887905a2033c06f85ad11d20974020437d80461ac42d2837d111e524c97a86fb0b2e1d02447c6b1092e4c6406791b524ad1c06358870127da1bac37d94612925220601186b1092e0a4c133892b25d221dc9f686fb29264c6406f925705a23dec06d4879a632037c2ea925690ef1ac424b887710f24fb438086fb05ce524c24f931901be52d43a348798a4a15ea380d3ed2b261c0243bc5a50af521b6af280e48e17034ca97817528c9152616283b880571f141bf870b00561cb42a48281026616ac79d8cc48a9311743e2416f8e3e0aec1dc402b805646443e2816f0e3e2e42015c02b02df2d6c39441338e4a299a015c02b0e5a1c941578d4e80571f1439694350e4a04cc22e8293237a053c140871f06fe05bc01585490e0e181c31688d682df1c7c0b748578fa605bc3838031230d05be3e9803315321a0c34486c705e904cea1a87b70e3e15641bf82670b4a22fc22e829313262d0c0a7816f1bc204ca421c2ad1083182432048318d2a2ea23e3c51327211f16011895d27ea511232ac0230e3a1afc30f938d0f8a316432a841b2b7d1f163b994e88f5b4c9c396479f8e3a1afc3e2875f11491076311871d0d7e10741628d5c8e4f08d41158a608e474544612470f9d3236e47498ea11592396a37ed0a31ad91b561e986d52b191ade4b386b7141505ce0b993d71cb51b5606f82f707a11b4616b941c84ff186413f93be8d7326f473f8d0f1d5236fc2888b2a8d5f381c56c8c89182a4fcc67146ad8456274233ec13f15b1195e04d830a8ca7038c15f464dac0e370a325d139107644d22c4d2b71a7a00c4173456d92da23544ba4561a8c60dc220fc561083e4b9a2b0d1091dde11ec887454da47e036a20fc48108e63bc2203c7271b3d0d9665782dd160d0bee6ad8f32851b05ec0d34029aa82250c03f82d48047008c2d68028837f06fc63d41f9883a463c60241eb8fee1e920b1c83b21c900a60148023070246cc974919104ce0b3c16882c50afa15a49e383d303d601064e589448053008c0208c5904ce16a42d78f1f0122006401380290d0e25740fc866701ae0324297844d0cd21984421846f02c507e647988bb11fa232c3568aac837f33646018acb27e6370a020c0230b5e008c02081d5005206fc332866918ea197c4ae828d134623b48098ea4837f007c017803110520b9c343849f037d075632f8560837f0bd4a3080cf0a5e1baa0d6c513159d065670388ad191101be03793211f19058e01480230ba6220476982d1074e3fb4767857d0ad2058a020c0230b5e008c014804106ca06b40df854d032a54ac14c857d2b550656011802900820d9420981ad037e00c417d81d504ce008c014854d0cce210c29695ab05020b4479d8195160a2bdc6fa855b1ae90756011802900820d9420981ad04ce06fc2a6866700620bec296872f255610742d48373108607540fc8281059e14b442185891a062c120fcc3a703f2101c48a8b04880f101c88691111b4617948234407887231dc21a8ac3266a362a0dfc41f0d0506b620f841304ce198432d852d14ce15ec63a868312ba271489c912280fb1bf437d8424808301f40148023035a1534333897900fa008c01481ad0a9a199c296804104ce108c96f839f080e0a041688bc1179206fa211c7050e1d101e011802900fa06b42a686670a5a099c01882fb0b52210c0ea84071da507562968ae10846449c88990bb03aa06543cf84b118ca2aba2a6c26712ba271433595c5238a1614a1c912a835b1984310865b0359108e5e4864a808314b401480410cc2008c20a807d04ce108c14c952b12d615a42be8bc117922b8489544238a5a00a402086610cce008c20a848700fa00c413382fb084615343258ed305a20e9c7f6856d1d9e058a325cae103aa06548f29113087634822a6c02304ce256c5e48bc105a60b447ff856d1e6d108e020866700fa00c429686610046105413385a90952210c20380e301a23b4c9ad8281037f16240ca4041882a108c011802900fa099c4ae89c50a5a0104ae2911b224e444c2388d6080fb00a4311807d0d0506b64bc804080fb01f433084150932128c0d681bf05a256aa0dfc52d0046099c5e08bc90a9a15b414081be8adb3fb42b4454d9782174c6339128835b06b4203c02305a221e20d6c415093201f42ac852d0cc2128c13388431da6355a03ec023082a1264014866b082a188c020c52d0cb631d40208b950caa3fb416585851781010637f807d073d00a601185af004601041b2840718b200a40488019004e4d0432985a91e3e15344ae81ad0cc2241447988bb10c622247eb88768a9b024406a84fd25aa1abc9c74407804601041b28031083e101c2b6866904ce15322b6c6af2666158614c952b12c1101e020840709fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c13a86870d6a17746a38ff50c0214ac52f8171044509d6140835b0b12112c16b82d104e9107e01581350ab2268a1acc02306fe016416283b684eb222c1ac883b083e18c413a43599ad60d64666435b86b6241c9768920889300a405c42cd8052058a13acaa11d41058e22e802282230ae415d90ac817346f40114041942e000a014c041005202e48b881a304fa199c001844b28f619a498240b981720104014815502220a6496f838327fa20e2088c275022200ac533857b0cca000c2258162822309d401494dd0172010401582670cca0b341bf816f0b4a112408842cd800604d42d2883b19e620fc4cf427584ea00ac05c8029026a299c17a82a1254209fe21385571c0e38040ca941d1c1509d601580b9005204d42d28e4304ce00ac67989b504ea0b343478e3881730104014814f02aa02e496f83831e3e00cc13f866728f61d5213fc041005200ac05c829902aa20e416b957504ce33cc3918c96817302e4333800322e219a4020947b0a5a09f4014844b0346282205cc0410052150413f871f295e0dfc0a78155005602e44c9845c84ff01042b08541008200a40a781550056169417a82a10c32126448a9453082e55044a186ff04fd150602080290056053c0aa85410bb60dfc38f80b910ad1ab66598a731cc2577c625467d96b2371a322c62f0de618242aa8e008bb701040148155029e15043358561925622041cf4541893226dca298878805346f401444079b7229ac5838365061906fe0da944e82231c7c0bb8541112203942958110805300a4133884d008247dc0df947b00060e9c1408f3b080e38b44d88c1c880f281c66f8d0126d233521d1c3a31a150d961b28e98877738fc1dd8c24837f00a48fb802b109a099c67981bf133e0e9c14083a3087626fa1d1c3a318890eee57393f3192d0e8e74c8caf27e62c1a166cba915cd00a68de80288173232c48188bb2b4a2402014c0b90052000c2258669059a14b435640b9909a010405c83a707420a7c38185da817300ac01482cd04ce213445f80b9074e0a04318837da5da241a17ac44b0006299c2bd852d0c950b36020947b054a00a433542a5909a24ac44083a28053213402082670cce0a8430c8665093248cc4529453234a1c1437f857b00521584169810b035d02e66dc8caf14d639dc72d8b0701362272020c2f50b4a4554152804101720dfc38f82cd0cca265400d83ba859b0bd405c85a506fe1c7c152857f2872099c01581352aea53744928261289a0b3415088d50e4e40cc798902b060a2562152c64501730bd41be80b9008200ac13386f9287215fc152867d05322582152c57f287200ac1338e430cfa0a944cc84071c6119f6130813529ba249446a8ae7149a367c3938b4a81730bd41be8267109a00ac37c8261287215fc4d3867d247202e400d894e8df3169417a43bb8e3e0eec932874488932414429888910c622ec44188f285eb0bd48aa802b2872269c5268dd70d7a51ca17ac4490e2e45c417a80030896010413e85fd0df226540268a088df311248b885fd05ea000c22586ad84fa57a4504444985ea0104224837f0e3e56f415c86ad19c2189a356c4490c8b0dfc322444980560bd402082670e6a04d45328ce109563a54419829925be1be49fe805308920c5c1a086ac906738c44d78cf3106625f44cf473584ce00ac17a8e31008221344d78cf3133e1604474844b00061cd47d889728c8b45bc16295bc85eb199402091f7026a00ac3338e4311d226d2020c2f500820e741c2815b009a014c322831f06c20c742248ce1122a1c0c37f8f7111ae038423788ad00051ab67188e431312339441a464580820bd41c2815b009a0dfc3df802b04ce19142d2826122aa15fc4e589a68c8b0bd4020826706fe0e741c1838502b60134495864519c2245438186ff1ee204d401586ad22e209f4001857d0e8a172ca5a8a088083213417a837f10fe0e9c8aa8040936f12648248415254921fe17a884d06fe0e9c150804122e209f4168844b10fe000a4b5c0cd01a22ff249ec28124890bd64b582f506fb45c42d2857c85eb26dc4b592df059a0e7c1be82c500b257b2166d2df0056099c45f82f5073e01642d28261287215fc4d38727127a272c1a482cd206d268e4d18e30936f0a8424c9481074525ae1d08ce1122a3a5409a802b04ce1ab48b8827d0afa000c1cf82d110fd1ab671889891bae25f441943679c624bb46a78d7685eb25944e04041945a0a841408267005601041b38e4305ea1ab2447d3ed111e25aa4c4c989137a56944cb46ad9bd626f21b3c36712cd157e356855e92e728f452b8a6b12e6379a4dad2f71bca381c6c7886f1c01268e6cf8e631bad267e60a8e0715b24fcc6444999931226f44cb95a5137526464f882be924b24944b3497d8d7a28a233ec3671b3e29343938f311efe026c33e496b8df6524a4b2ca7d045641724adc3db15490d9e5558a0b19b20d9c6714925926226244928c39136d0bd617a822b1499255e4ab8d0a92b355c42f78afe92af396c5358caf2bbe31123e2c9b7124a1f148d844079c7e182c8098907175a28ac6c78d2b080d25568c18744929f1efca1c8fd4928b562c68246eb8d621baca4c868291af2cbc3a248d591aa2aaa356c8d70d5924f65658b0b15b2569458349278bde213cab846ada6261ab41fc4915a8f2126246bc2f50e4e) (ReplayFast.packedGroup 6 0x16420f41f980520554aba80170cd245c405781f882ab00a400b8267004619a48b8871704fa1564111829925be3c7c42685ab07060e142be91af026a05540d18991143a1a348df803305aa108c16b8341084e09ec36e8cf084f746bc34686dd0aae304c8a88c868447005c01191710cd200a42d581f98afa058e48f854482a7169c6da414fa87202e200bc0290b4e00a400b8381073e0a041d081350056053c2d58a670445053e58a8017805216bc0158029002e04d42d58a670b4e02e697b8dd6802f02e40148017029e0a6496f8aa706c6169c37f8703070622a4375831e829f00a42d3801702a61c7c0b1802903e60dfc0b7802b04f609fc0a7815508ba0a4c0fc85ab14ce0a7c96180030af63fd471885291d7e232a14fc71f17a509fe6708a650c4d09ee332801683e71c7c9f64163a37a054e0b18153026a02bc015826703a9054e057815304ce005c0158665054a0656357802b0d7a099c4ab8a671492000a0a9c0af002e1994015826702a5055e1b795fc802f00a400b85ab04ce00a442681352aea00ac2d381d4802f00a42d381950e3e055c01581f3029e005c49e845d0329005e015943506fe099c15080170c32186c4828863120622344098908802f005c31b41f3a37a065601485a70329075664b8a4d1bae07544a28e1a83ab375c70d958b036a489c61e4195805606541338cf30d5a000c52681d511da10e46448c152bbe37920eaccaf188a577c72d41958052169c8fb813504ce00ac0578a6725ee390c6718a3d1bde504469b4157805200ac0ab82810542169c1b3415788ba055a0b1c5a70051055e01480af0b4e099c0158162808304d40ab804082c7157c5058c630d6e33fc02091c282af50e42bf87c51bae1c9caeb8a4c82a70984a1c8e310afe000c67987c51bae1c9c5268439027e414c6bc8f7e815f16ac01440419416259c09f8ce2805301041c091b303e600a2020c04100460dfc22e807d005200ac0578041004655d4a5787b708ba0a04a2e8156808300a4020884d25be0e0c14c80af03fa4b32020c0290056010433386690b5a0d640208667005202bc4bc85a9285616b438b91710afa09f44b592e91fda054c92180b507060e1421182d11f86463c4aa40418052065422e828102c600ac8de80af06fe1c7ca2694af253a1edc24c94390b0a42f40208364832b06541508281005602bc13384990bb20e8a0cac163005600a41d381351fda50e44d1866504ce00ac0148fed1c8615fc1d39439015e0e7c38286ff04f604d42968d4704fe44e489a90bf0db60aa40ca868f0d71055e22588e90932160485e89bf06c9054622580030a5a50e42c2864a815f00a4015816303aa008caba837f295e1edc8de845d026a055c0a8828105261c2c3e98c59015e19a417394390946088e97b91e2815f112c29685690afa3c047fa807d015d07560b1802904460754495888f073d0756aba81d48447058c014802b04460b34a95829e859b088c0b1802900560b341acc7b7053d0b3601482cd25d21c0c37f87052486054c7f6822302c600ac17a82d10b5258444b591af0126508c05a86c704823f0a166c22302c600ac14fd15505e9088e0b180290056199c8e28173a872160c0b2ce430a5a351c8a590fc82c716b4014407d8e36152202cc2c508b900a6014919107024b7c02c91b30446008c09a82a1050200ac58192f902c90166014816323220a7c150829323660e04941817300b2491c0a784a313261c04359844b08da01f202cc1730cd2099c01481630b4a4644015838125be46cc09a80590afe09846ef892482e7088c011802923220a7c941816323660e040b9871b1326053c5df4173859a058c01491b3026a4644150828107024b7c941802b02e6491c1ac82d702c90d6625186230d110b362d281628447058c01491910542088c334827d05a2112c00185a52609088e0b1802923220a8401585a50af6112c24c8a6721c905ce133802b005246441508cf307024b7c8d98135287224944b28fdb0e4e249a0b1c029070246cc0b1817300461c6c111919106fa46e2111c173005246440b180230e360b1420f4173805246cc8c8829f07024b7c0b183d1054219a413e82d10896000c982871722e251ec81f867f0be21a720b2c2cd120e4bb4718416380524644149838125be46cc36a83d105e20b5c09a82a105024a0c0158267089616c40b9802302c60594923822307020f448c8919f20aa29a416183b6859b19146dc8a6b061a2c1a111c6230bfa065c24b931d1dfa10941628efa82e716c4014919105260e0496f91b30daa0a8433586b1092e17cc3a34165893222fc3228165229a2c1a0b1c49911d205cc3228df8805300a4011822308920d640b14223805200ac0119575295e088c1668281093217642034223893e11240a7802b0052008caba8223295e50d413382cd05020a4c1ad87010d6a4c644718772893f00ac474849f0932112409a8ffc893f00a4a578022883f008c1bf80590779088e0148023044646e416680290046088c2248c0906fe1c6c1bec1971b25088e01482cd054200ac111870f05020df420f44999076592a20fc9bf0e1d088e224802900460b341118359977e0b1413ac71b06fe0ef40cb91b884470b3416280290046099c0159575295e0b34140835b0526238c224858906b22b04173829f029e127c2258cf50b62)) (q (ReplayFast.packedGroup 6 0x28520fec07d0afa45c4a1c86451f4101f62be8153065650e43234077857a01f439293270b0619ac1658ee900ee1c7c001864b21de11e487e86e3270d01de03e87250b064c9c1658ee9058a41cc01d82c9219603cc15e829903b20ad4acd8b2708d6285403b875d0ed2493c0fe8f50856b3e842d482b485331c942c1932705920b2c0a982612b02410c8e0815d2086432c7748fa10532517c8108eb1234501f60a982b90cd2160ca1c85450b5e01f2325d2ab263a1d02323cdb50b52151203ec44b00f91916a798dd68a8b50e42c182611d450ae615e832b0cd50a9627986d282a704b4154812d054a0a4c0a986670b0223a42d6815d127e3e820a9c6670b0650e4332815302c90a4e38f8293200d0a9615c82bd025a199c2c088e902ba31bc2d686650a8a0a942d682bd0cce36d471195150c32044215cc12d0cce16044748fa10e5a199c4748581057a0aec15c893f18de16b433282b51c46545430c90ad0a8b28842a24639851e5002313c5ad02b90ad62e991031cde2ed40a08f951bb10a667f28ee9075251bc7d086cd022a47b2125c02d00360aaa096c2b5053204b412586268c6f4254273909c825b0ad412486370e420af409695d08c6f0a64ab442b58532160ca1c82b48c5b08141018fe528be408215ac2b52ad1189e841866a8c230c9480243ff82ba3e8215ac2bd21361c84224867b0c720fcc1d490d92ba20ffc15a945f06be51843dc90210c2242c2312cf9f1f3211c47cd4621924624a434a80c48533298c14c432b8afa46e2138c06504e20cac91a4545855231bc2d485448bb318642ec954a8c370a04aa545dd9d664ecc1c98eac8bb718649f045d9a8a642b214cc2990805174634a8e9a8a872b640a289d085330a642a14589a8ca1a222b6c623038e1f4c14880ab2af11586a1c85850ac115269c3854923920102116c9971bde08b451e4561893252122afc38715a515068038ccf230615042ea45498ba2401a2a2c5d31a3a14b418894390b06451a2a1cda52859092e15e87212ba2092c7be81748a8355b470b452b8a5a112c2bd849914ce0c4489a45018e3e48b21a6c34d15e9127e0dd85008623251c74483111af9126e2898e8682df4e1c6678177199621dc0b780e4892f333c0bb81e926e51176a82963687ff0af439083ff2ba2092ca9f444987120ae41dc407ba4ea01ea1ebc1c707ad109624d8032884757e41679578884303ec0798ee684a30944afc42f385e627aa20fc36f14251076176957906de02b4509440786e64032179c2f314250f0691485ab07750ef61bb8bc48777005c15483bb148a2ddc53b81451b9d0e0e1c683828777005c1dd8abd077a2d4453b81451b050ef64ec8b9f14450eee1dd8abd0876473c6ec43bb8e660d3455e43a785120c221d1c6092b610e7e4c2898f086625d21c2ce8b0ad905be38f9007070a4e1c36382bb02de2ee21c2c2bd2ba2092c932434d8c520d321c1c6252b690df6a948f08818f0eac063436f8c463f9a121c4ff04850d9e022935486cb038caa940c78662031a1adc08f15690d661768c6119710946176965107aa229c27c8250869b10ec21a93d4863f0ca43ac42a98cb60a9615285ad05510bd646d908f05cf1a34a4542cd8e3e0e1c9c389cf17b90aa600b87290e1a2de452389e31ba10a9639294508543368481a429f870e4bc42a1862c853308641db41af8af606ba149c24b24ca0eda0b7c6fb0e0605bc5ee425588062cfc0f78646848b091412a80b884ff0bb49af427ba4ba4b9213ac32707ea0d32111d52700ae55e20fcc1af2be206aa0eac26b051e03620d6c487032b1a3488f416387820f4a0a8cd8f01362b620a7c2131f6d02e6a948040815f13cc278874680fb126487240418d8e1b14072402b85ae00a624392a480472b9c04d8d9e802f005c014867b002e19840118041005501666f7843b1b5d010600b871d00520e04941889f248e4ba49219191236600c4310841d168a1b52015c01700460104015865b0b5e16b432f82f48083005c32f802300b2005c2d2865b0056010202cc02907020164532801700461c7467091870e0e187c96f86d480b346cc014c0170cc2005c02c8017005201f4015865b0cbe01062d382f48053005c02c802b00fa00a409a8a67017100a68de80410056005c13380292a5619548e28fed05020e8c05786ae8053099c03e802b0052213409a81d4815f4c5463a4029805601f413380af00520652057c79f002d010600b804100b34a9c0114041802e01041bf82bd2b790106133802b00fa005c42d8041084231640578e3f1bae053c09a83a70542016471840af802e00ac32d86bf10520542020c267005601f41308041029d01f600b92a70b56005c015807d109a196c09a85a51c6223fc6eb407d8056099c00b802327ea0eec6794059a046000a014c65b002f005c02c8381232201f400b805923220e0496f80231e563fdc00b80592366008c8b885590cce000c38b8669026a0e0496f92830052099c2d5857d248e188c41487070d1a14e405781558aa6336a057c5531baa2ea40d686da80b300a42d780af02c6055402c8275002d055605781550446005a0b1d1bd015d05560aa8017015e1c6c1bf9171237a15f40cb80590779055600b80af24363022057c155002e00a40118669015e169c4af415583f200a40aa9575002e19a40b182238e36) (q (ReplayFast.packedGroup 6 0x426c23e84772126494c84a40fd8b32555c2cc80d1213e03f49299092820f07848f98f1a81fb1c3484e80cb2132137c073847f1daa041c07e8105211a3ce481686d9096e14842f28ad48e1b032c84c84df0b32039c06880cd25221d7c849909708ce11fc04584b1005e007c76a917b020e03f49ce902d211a3ce47e985210652018c10292188b33032c84c8d53212a11c42cc90928e03080c102900b273e3f4a2ccc107211a019c065909909b6041481680fd1e7202142cc87010ecd16660288521095e12cc95690968a43238416890628197040c0848f391daa166497285990a42427c0848ed5021a40b40818f39021e423428180e701a2033c3ad875d0fea1da4157870d0e4e032c7c28735213a1d2c94090930dc6192441e92b70d9e102484b866d096a138c249474b9daa018404286370e011cd676a8727213600dc2fb955710e6016c371852d095e2384050906305fe0c0c31a86878d0e4222393c48108f6424caa390948e47424c390d29121290d0e9a388e105fe0c0c8318efd2111032e3b087a90eba1da43ad806103c2032c3e5823b04721ef483182ff0686422477e85e92662425a386c20721211c2e0cb90568b33042476a810d205a033437d452182123b540818f39006e043481680e70b321c2c84e870d10e6148403a870f82fa56bc0c592691f091486386909509d21c2c84e810f211a0ca40848ed500c2040c79c8085021a40b4073875b0a42205c101900a8e1b1c2c84e85992126043c846832902123b5403081031e7200dc086902d0e1a1d7c84b84e5096a3e1c805852125c91c2e2cc810f211a0ca40848ed500c2040c79c8037010a043481680e7019a13ac104938524561c2c43991ff0e1b042408680d1019a05f496495ae8e173b5481692ff0df705f4ad7818b0df514863ad810f211a042476a806102063ce4042810d205a1c0406680cf019213a42729095212e4e042cf852123391666087908d02123b5403081031e7200dc042810d205a4a0484a84e90b32426c23d90a70eb61c0665a90908b334a0484a84e9021e423419481091daa01840818f39006e0214086902d01ce03342cc9385245647fcaf5817d2b5e1bee82b8f848b33043481680cd0412080c84e900b0b32548237cc24d010519fe1ef867e8dd7325c6eb8b2d16fd1a1600596008cdf509c5d9461d8e6e17b22ecd237050253922c4c7450e8616cc34685ed07ea1b7a2afd23705020fdc9ef92608397072c07281d120510d6e80682ed114e5944630836f0dfe0f5427c874522d20d6a2a4c2ed114e59446308b8909f206ec8b48d8c85cf16dc8b982e70e7100a616b80290b291506a148674867f1b2c19f84690d09128631a844a883f27e40a28c14879b11cca5187ef0fbe15d2184c59f29650b663b684e3011603ac3e5877904720a0c16c866f06110e2620684b5261a2ba404f408981124b8a1b2c2d31dda18fc1648ed485df161c2e9429582a204ea088cfeb2a52005c0a986670c3254a413f81510cca196c20f8111079a39c414a83890c3a0bbc2a085490942169c1b2454994ce15ec3968db48a8307a4436441faa5209fc9c38541048a15221e6c6650cb618640a890ad28c610021b2c3650bb109feb1a801702a60244013809301a605d42c44151870e419400b81512c6a054a0a8c40302a20e1c8328017049a054a0a8c401070e4194637855f26d6107c33d950d27420544375827f079a43e45b58f530df212cc29690fe8df336fc6e393bb1b9109fe1c3906518de09fc9d046eb8dd64e820a8d3a108060544375c3bb079b169c1e64151870e4e84112906518de005c0d8950d0abe34742d38a4d03ca054437595cb16b91bae0f1809b0dab150c544441f883e10049a282c918e1107e20193a108020e1c832821703d212841e6d05505920eda13fc5990ba5088e30c8c5105da552c13f8b6704450abe37c86eb1a820f341578d46879b0f343338d3e879b1bac6a086290006352442f83cd18d2107c37d86d51a891bee1ef874a8dab18a40018d49239e19a46a3441f99861bac6a092ed05123fac55943cd883e350c1e689cd15650f361e68feb19850f3620f8d430dd6350431480031a921a7c42f86d5079a2f8236ac6eb0c52000c6a48ffb1a81107e31480030dd6350436a8d470cd24bb414082891566107c40a46d58c521b5237cc01716791bae3308d470cb61b5600191cf1a911b3608a88b48d7f391403a455d8aba293235ec63f09d24e8a35cc067011613843bb46b7864a5002357cee50d5b3bac2c58ec68d0f09cc00b82aa84a309441ac467f8d22342439f858b24810d9695283652631107e176835511861a12153c61905da0a9c20f46558512005c59046478b522cca322c4d909623cba31cc4712b4518b63c587e909ce27a485445839b762fec1f18cd48a8b086ca0245019b3606eca1e86d288934aac2368f2920d50cae73e8941031e060c76242bd8036219a15cc0cf25c10ad6236846b01a23f3214cc06100ce3b8a116c4eb09d243c20fed44b1f1505963d6807680fb0c9431c407782a601f400180770cbe19842c1943903fa16bc0b241fd84c2410c48e8ebf045901de03e871f089201dc28081fd22aa160ca1c866b21361b5c032864b21de0a649ca9277009a466404181071ea243f482190cb1ee6136c31688a9267e42c214cc71f0c9650e42c180032b36) (ReplayFast.packedGroup 6 0x553a0eec01901fa426c24192ff0eca200c3b087a90eba1da4074870f0002177c28c84dd09be136484e909f212e009404983432016423441081dd20590f3684c84ef1ee903f600083cd01fa424c20985ab28f103f60008773079a1c3c39a8ed50ede136407e47738bfa42621e6c0010e1e1cd476a85df212a1dcc84c8d5309b603d43c784af0a320f343ff478f8ede424c07a870f0002177c00c80cb1f5251e479c841525fe425c3b284b31f811dce2fe80008edf1c3c00085df0032009c2df92751e5d1cd60d183808e3312bc26487730a311c3e2d680008e1b427c194908c8d17402c00085df0032120497f87610f5220840c9902c836f4bfc07481b68c2f1b5c37486e3211a427c19492168a370c8407240799daa006403c445f89fe03920b4c7e90f16117c008816880f703e400c807a879b3b5400c91e0804f032c25784b72b0e3ce2000c0cb079a4f3c345800121260abc28d88730c2e009c84c468b8af60f3230bc3cd0002424c065851b10e6459c84c43cd879a299c84d43cda136000484980cb079a185c34543cda13a45c4392909b0002424c386902d0cd20f32386d1991daa1aae24082ae879b000484980190196178c1e690950ebe425c20684e30d563b5401e848101e201d4633875b0b0e1fd43fe849121321bee257926c8d570004849878f0d17426402dc47d055d000602d90950002426c53391710d164274157847b08ee3b548cc902d0cc219a42f18e251c423a1c714468b8002426c533805b212a032c30b90990cc711dc15740018cc6133400046178cd245b2000c57d034240b40cb8fd30196185c76a805b212a000484c46638196185c2bd855900b6109c09a844b0d1642646a986630aae22aa345c6630a59185e0d185c68b3318cc6d0405b80b646342cc868b15f6185c6d0871914ce50ca345c0171f21166602d84132759161600c845d8b7e1d94401864501f9010e7dc8043096e117228dc0cb08fe4f3c76a427388e60aba133c0190ba639bc84e4181aa2e15ca0acc47b2a224bfa013c65d1e5100660ac902d04e63b5401382731daa056481680cb02fa006484c86030a36097c10c8fd303023e14130826726d9148600b815302f1146e0ac902d003242640be84958c061252139c01921320564816817d019609cc3018315862a12562c286030cd20e762d7852c862b180c12f93c12bed09ce84d801921320564816817d019649dc0418f850036060ca9f8fd283ef3d8c041401982b240b40be801904e607dc76a859d247216ac764835f04c107de139801902b240b40be80cb03ee097c2ff85ab2136561c29041f784e600640ac902d02fa08640fb8fd304c2060420083151f0907de00c817d272a056481682191fa6006476a81811f0a16ac0fb4273803205640bac1fb2059006600c909302ea038492982730a060e266a982ae84e70064139909282eb006484981751fa60564816817d0196171c76a81811f0a3db4065817d0032424c0ba8fd30b8e3b540c08f85071244741c0438982b240b40ba8fd3019605f400c90930b8e3b540c08f8525e6097a0bac01921260564816817d03263e141398ed5031e426c2c0821902ea00bc00d81790e5e44bc319845084e705f406585c682bf04849d8404f81de28dc04f4027a1361a2c0c781931f09006679c80ef02fa032c25b801908e211fc84a8ed505a2020c1699063003e423418388e1107a1dbc84f87570652343200ccf39096e010c2138503009e09cc1c4839d0126425c26a840d0882005c013801902fa21940af81411f090e761a08ed500c212dc02180ef010a0564816817d03ba5564907875d0eca48ac2ef8769100649fc28d81d925120804848923d0db90e260278ed51e721f9c3dc4273809e3b548468f390e1a12dc3b587f90ffe207c470929905fe0c0c831909f211209cc77e833d05ee425c3368f16809f3ce41c4801f009e0e7483143ada7323f4a1cec4b701de05f4169908d11c21dc44019299213e20f484a84db0d56146484d85df0af90e260be80cb0105077626f84dd213e27ec84e415982fa032c0ac8ed503ba3f4c0bf947f1f090dfe25b94c083bb05f4a2f81591daa05f40ee82df9f0a032c80581db262e4e548318f3905a64234804909083bb04840be81591daa005c683415982b201c4112819121361c3c0c58f852b5e05f40ee82df06fe0e0600b815c86ff005c0ec80e12016427409080f12762424c01e87bf077216a438d8b2717f215fc79c85ab0712129484b42df80e2089437d41dd80e2089439a95ae82b301c4112870f213a062c7c295af024203c40be86ff0e061edc79c803707020dfc9d8909302b20e7484a86372062166401b909d01e207741c4909701260b7a1ced45f201607741c480fc82b304849d89093006e01c4439847f0ebe42643ce945f212e056480581d907110e06038822503163e141d695ae85bf424484e87bd2126016c0af839d070225ec8318409082a0b7c22f909721121fac2c5952d0fee19b424a47bd88164a5422f47b98eca4b023dbc071044a062c7c295af02fa3b3c029812106fe057a3d6d097011632d23cfc5f90af9058600b81608ee7136484b4759aaae427a3aac7ff0fda52823a5c75b0fd23ee2065c0cb055d1c3e816870f1da91cd60be945e8e1b48ac9604599a8be402a290c18f1f0903f63af90968197032c84c80d101fa)))) (q (q (ReplayFast.packedGroup 6 0x4ad422686610b5e506a08dc483036d01a684c80ef00023e1401f801900d23b5408d909726124c3a08dc0690ebe0e22034c04f213200047c280190196014434b85c7205a06747e981c1212e105408d820500d212bc226411ba13203bc2ef85e5213a2f0c805811b06ff1434157411b80023e1401f8019013e046c84841c181de00fc259809f0ed6481c78d404f809e42640008f85012a006484983c724fe3b543b59207055e11c423e909521361d7c26a8027130606940ce845d2059013e84c80ef00023e1401f8019009e426c0e0909308fa153c93f837f0ed60044ab341c1809e426c36b909901de00047c2803f0382104c20890970966136404f87711006147432f85e1256a4272208c1c10cbe4ada0e0c04f21324254331909a809f070436b909901de00047c2803f012a013c84a875f212e12cc26c809f0ece1dc43fa88030a3a104434b9291205a179484e44118bbe1d7c84b90990032424c26a88450b0e104484e85e5205a06944c04411aaf64aaa027c6d7213200047c2803f09b6104484984b708e2013a208d099038200047c2801901961a5c2e3902d033a3f4c1028411212e12cc03485df0a3f19a42bd44118382014420a93d283831b5c84c80ef00023e1401f80191daa0f1c849841125fe06dc3ad8765095e12cc40190970ebe425426d851f0bbe070484e8bc32712402c2c38292838303bc26d851f00323c9c316902d1fa64e6409481c08823426400c8ed5078e424c36b80ef1aa61d7c209909708224c3c2598771100614742ef8afb0a9719742bd452181961d7c6a986e91e09130676a906300322c7484643c989820082149c0011f0a077c08b875b0f2e08340de426780023e1480581df1daa03a400c9093078e1e0484c909b09da56e2106c20d212107062599097012612dc8498415095e03bc0008f852016077c08b803f0032032c2ef850d0a423b5403a875b0eba1e5c8f488cd0292099c0cd909b0a96178484e858f152e16e40de81c1064219b41068377246e45841e442678432032c949825f052616a413345218432115e0cc852124f50f162d7905485b33f4c083c20500023e1408a806303c203ac01f808b0032032c78d81070f1a481c8ca85df0ed247a43d38f2d029212bc25a909300a211348da8409213a0b643a94381898a0e0479c876b0eda1da404280eb240e1ea41e2900b18be115a1e2c0eb00023e140f083c5003247ec7e9819d0af9115e22b821f0b3e548222ecf1b1fa5115e84a806700023e1400c80cb213a18dc104926310920c847e9821d14bd0f3679c85ad0b390f1600c85df0bee08ec104909c804313b40658020826f00047c281db022e006484d813724423b5416f9092870300047c284af098a3cb479c4343819613b40008f850f361f041a1908d108e0f121a1c20300320d0a1bec019067242341a1c1dd21210b7e20a80511f9504de0008f85040649cc84c80f1026e1e0484e90932522175c84a858708f6529a13ac20300023e1408b8fd304ea3b5407888230f021e6c84981bd052f161c2eb4275844a00042ac81a91fa63e1408b801922ca424c910877f0f163c6a100cc5f2129077607b929682b7045447390a8824f528c5899220824b52947e940fd80023e1400c80cb2ac60fd413a8f39047e0bfcaae87ad0f45009e013841301fa014422881238cb62bea07ed099004e104c3af909701fa3b5407a80011f0a00e42ef8019024646048d487fe8247009c84c84130ebe425c07e883d213e2bec23386c901c2032c2d5844b06fa0aa432c864c81fb12bc259844d00ae3ce203cc483055d014e0008f850032088410d821f1fa640b480581db2b41009e2ef90990032424c013807900a6080407090930bbe42640008f8500321d7c2339097003e12c48bd902d00d23ce42d6960e80f3009c84985df213201e42c28ed5034a160433082b480f3009c84985df21320064816805300021d7c03c8fd3273e067416f4079a126426484b84b109b2022c07c85df00023e1400c80cb00c608140348f39011a583c0ec95a1244a1e943d583210fee200c07294070a3a13f4349909e80a7117476a404d833a4b2201ec5bf24ea1912013d0932132426c23e80011f0a153c694400181961c3c07e83432126115c84a80011fa604840939099004e225476a81dd0ede3ce426e84d9011a014c5af9255213a425c8ba815b08360a5c2a640018686424c00c804d0246402c09280011daa00f493c8078800301340938457212a000407e870f0702067c30284fb258d049e026802f08ae1e7484a4125824e04940178457212a0d0c84980fd213611f41e6404d8686424c07e909b0e1e0abc240804d1da905862fa909c809b01340b0468b807a429a22bc4570b56000222bc0fd21361c3c00c80cb2b0e3ce422b90970d163f4c44a81591da91a2e22b909709c2032c38795871e720d0c84984b501fa426c23980010bbe0064967928f0fde161c8ca87df070247ec2ba900b078239c4ac6445781961c3cac38f390e6a426422b80010bbe00643458fd30eaa18dc2fd902d0ee6539c8054773aaa22082345c0fd21360d0c84984730e1e006444a8ed525fe1d6c3f494a3213a527434547558e1e03f484d8343212611cc00085df00324b3c3f787df077615d239ac0fd21360d0c84984730e1e00042ef84db004e03bc3aa8518868700042d5870f002e) (q (ReplayFast.packedGroup 6 0x10c79c80250096426c0008f850196425402a80b3095e1314264909921263ee4a82949a80ab004c84e909b212a00940008f850012402c08b801903b2049c84982df078e4262012c013213a010c79c909b090e3b54226820101e2426481684c50ebe425423d81fb00023e1400c918b0776424c2a781812945004e0218f39099613dc0008f850012402c08b80431e72426c00c80cb098e424c00980b7016a3ffc0ec801f1daa48843c084a50efe02fc2c39286802700047c284c72126011c27b80092016045c04380431e72426c06582ff0026007c0258055094a16e476a90630b0e19b40308481294e40b454b832105d2422413682e10f861d3c20581c08027131c84980431e72032c05981d902ea00047c2909b0012402c08b801924421e0c10191eb2132056c11082748013010c79c80cb001242742cf821f0026076401281d3003600bc09780b1201a3c0a009c1372132426c0218f390012427427b859f2716424c23e80011f0a153c023821f0196024c072801901763f4c08a92210efe1e2491887e90fce528484a916317a212bc2208013017a57740f6902d0bce4eda05ec66d06420f0c17882e5211102ee004909d043e010c79c949d025202ec9d59443285902ee0218f3900124274a4e81ed205a167c0eb84f72716424c04981372132426c02580bb095e02f41798f02817b11f40008f850a9e011c204841b088242543f087ff25a102ee0218f390096002484e859f03ae04a427b821f0126032c7ff84a910f601049424009826e42640218f392136121c0008f850032178410080bb017a07b48168209018603e411d87a70f46481c404921d1fa608740948009212613241c484630126032c0728161094d002607c85e10032082411d87a710121e0c3d18093090e00047c280cb08fa567c003800908c6146c0d940bd8176010c79c8487026e4264100909b00023e142ce84c92126153c23e8a0e8177010c79c8487026e4264100804b2136178426e809300023e1400c81d90b3a12bc2649093008e153c23e80bb0a321ffc3f687e11012528c2208577212a10241e084f52c7625c41dc40bb826e426484d80431e72076424382010b3a1324849847d00023e1402384af2472178426e81b1003202f405d80f901f640b484685210626488c7e9908920c609b40a785370b29080676a80f5089904de2cd813682c319b4190804b1ffe00cc17f82e904d20bac84482e1193a0df2061c5e300023e1400c8409082a106c84990950a9e11cc06141378196010c79c8137213a1314276909b00023e1400c94992716458c25281ed21264254204902d0a9e11ccacb4137898a024c2cf821f061255cc017801f0c46474405a90110be6010491d4043a13600047c280cb007e010c81680eb03c20804027909d026e402c2cf821f0bae297c849854f02c23f4c64c85df178505862cf84ed293a0f140eb84a905e216b441593c51e9904de021902d040242740008f8503c2013c84d8117040609d4110815b0f06567c09b90930f4a175c8fc962282b71e9c1a14043a13600047c2801900863b54074875f212a11ec97f815b2016077c3c08293009e0a5c849415b8086121c261909d0b3e46142438043098642742cf8ed521361d7c84a847b09ee426402781d9293a460c0b08fd280871d7c84d90950086424c16f909908ee056a021d095213607dc7e980011f0a089400c854f08e61494021854d02b642749cd877509d21b8c84f41f7819608640cc81f68a9b153c3f787df0bda15ba292d21d232e528a0add095213600047c280192132013c0ec81df201614847e981612a3642742f0815a82c300047c280190bbe05840adc4db042618b40ad8805239e15d2290c21722fa143609493768403121c26180011f0a426c00c80eb041207842f1804f04760b7c3d390930fda528c10044c39daa03a4226d09b212e00047c28ed50072006422690990906178403a87610fbe130c981909288c71fa42f09097003213d427c9095213e118c31e87290ae9130e84d844d2132178476a848309ba00640008f85007201d43b288030a3212bc3b087df08960aa42ba444d819613b422684c30a5d113684d80011f0a3b5401c801900e61d6c3f4844d2126528c0e0444d889a032c78244b7aa2201d2226ced5089a418c00c80cb0dae1ba429286e3211a427c079832924de1d8c3ab9217069e3ce417f9338889b18d422580011f0a12bc2678f39089a0784300902c889b03a40008f85007200648014411a5024252181d063060e423402780011f0a00fc00c86e905a614b476a84af00d303a4801404f889a42342088ed5009e01a402e80190c6a12dc76b82ff06061a1a25bd29f1aa51136167806888230b44034c41120c600047c28069022a3f4c02780cb05a6171c8468199205a558c848441188223b5400c88368823130476a80011f0a01a408a8fd3022e402c10e8011009e4264077803f012a00640658b83108e01cc3ad875d0fd21da498790970a4213d4b139094823717842b74069a13201a484d811b078f0abc1c4c47703831d7c84a411b80d2426c027909901de00047c2803f0032425c259809f0ed61dc43c188030296046c76a81c108ee156c84a918105a6551c84686d9213d0706027801900023e1401f90992136425c259811b1daa0144077809f0ee2200c26c85190bc2427478e90950826) (ReplayFast.packedGroup 6 0x47c28009212e216400340538822001c8b2819d2136178c004909709c6082403382d105a6418c84680f701fa4242009c0011f0a07640f0918b1e71001e0049097000e138484a84e50eb1003e0008f852136153c1128009212e00647e981a9022a4e540938f38800f004c84e800f000e022484c4007800e427c009909b001e1c9c76a80c32122081c84e82250012425c04580010196014c849916503520884948800b212a422419680670ef61d5c16882d320c644cc8464053800e427c009909b001e11ccaab9094801f001c84f9091040e004c84d909d0012425c04580011f0a032c0588ed5007203c485381290eba1d84193832d0ed21ea4846800b001e014c10f8f390bce402c189909903b61e048c990928163424406180ef01620c9c05a40ef802642740339095213600047c292912126153c44940b1a13a001c84f84ff2122081c0049097011600047c280cb24c61dec40b87690eae1e8c0078f39011a012c07781d903b602c480582ff043e039419c85b5211903be1038009212e022c40b87a30032077405a400f840e00047c2801903c201543e581dd04720bfc84683f30dcd001e84882070026426c84e8009212e022c0008f8500321a3419a80072126003c79c803f01d60784077812925224254033840f24263eec1b287a303ba4232094c061025103be00390930026426c84e80ef1daa11ec39040ef801e3ce40008f8503c203ac003909321220cd4103909d0012425c0458019252242540339263244a1da42ef82d106061f2a007c0072126004c84e80cb001e02240774129a3b6429a007c0072126424419a8013213642740659291212a019c00780efa13213c426785f30a5d003e1038009212e022c00c80cb01f2179c3be92251006076438c8fa8800f004c84d8009212e00047c280190a9e003c00381271e72224c009909b08fa03bc84c4127896a1f6a007c009212e022c009909b2122081c19a80011f0a003c23e909901de3ce407584b50237542493140efa77a4272007c009212e022c009909b2122081c19a80bf1daa003c061c0f70169003e00490970116081c19a80bf1daa10340008f850a9e011c00c877724c63eec3c187e1243e1e8c22084af096a3ce4025859d1ffe076417f81dd244242340079329205e422205fc061090203c48ed868a8113426c23e84770e45004e84e8009212e004c84a806709c20abc04490991aa611c4380909305a60b448469063212203e40049097011603f428980bd9db632d43e44089855e42740049097002642542708067011600047c280cb09e217dc2978535095e022443987010dd21b8c846909f01ee0ca493187691e5a02de2688f388113427427885f701964fa202ac0011f0a078402740438f5e1fdc25888450886161c31480030ba5004e95580cb0026009c010c6610af5004e27d85f70a6a197c95540098ebe015479c8043205a00047c281e1009e004c84980470012006401084af07023b5443981b680f700640318061105e3f4c0ce8ed480ab132c021902d0026424c0008f850032032c02a909901f202dc07084d709ea13dc27c9095213a022484f84710412179411d81d903b61674059900b1daa006c2df846100f607443ad8f270b0e203c34a85c4816f070405b80090be202f476a8fff05fe16740ec804b00aa426426d8067016e010c81680f900023e145e1900b010e045c10185a90952424483c90890d024ca484f908d066a1b641a840bd80aa4264009909300321d2c2df40b7808640b402a909901f2004c84980011f0a0064065909d04121794044823b03b2076c2ce80b3016e402c76a801f08fe16fc253875b017a42543168fd307d6543497e40bda132004c2c290928113070400990930f4e1fb47dc405580420022021c00900aa3ce402184ed098a56e2021d099038200640099093017a3b542df876510061d6c3f4922b01ea018402a8f390012481405f8fd32732010c10c801b2016021c10684db0026424c04980cb0eee0c8407284f9213e022434c8329211218e484684af265102fe26d8009017e00640099093017a3b542df875b0f1648ac07a8061019642a484e85f917862a5c8058321010e082c3bb40bf80023e140898115075902f602a8f390012032c025917880ab004c00480011f0a032c02a900b03be013c04280bd0ebe21ca05ec0cb000200240098f8500aa402c0ef804f010a3b548498047003206dc2578266810b180c0d2831480ab021400480011f0a00640218fd3022a556c84e821300aa2844190875f0c6e1d4407480ed01773b5405ac2d32119015600480431fa6556c84e80011f0a04540099093003242640e0847109b6009685487950fe64b3a009c00900023e1400c80131e721d7c84a80252132013c07781e103be40b480586971daa354c35f875b00863f4c316955b2139010e0949398804b0f24004401380ae004a004c0431e72009402580092126004e26492ac801302d40ec8055083613d4004900b0026427410780011f0a045c0218f39213600642a792210efe1e243cb880d037a161c25284c5213211f408d40b580863ce4012804b00264274004900b213600047c28019019602cc26284c92132424c23e85e10a9e15bc2f084dd08fa012c06580b3095e00047c281170032201c402880923d21e2c3ff9221243a14640ed8fd301f640b40b6908c80ab))) (q (ReplayFast.packedGroup 6 0xe40078fd3022a002484b9095081e13840338007205a022c00c8d5308f6426c95d909f004a427410990a924e21e343ca82690fee1fcc24984650cda2174350875101e603a48468f3906264bea012c007205a032c2668054802700047c28ed51fa6002484b909509c20064849887300d9003e0008f851fa604540049097212a1384003902d0032032c257800f2132004c84984b51e7202340268873004a427427885fb095a14cc8c1864706b901b602392cf00a71fbc3f991950eca5864424404d80023e1408a8009212e1384003902d0032012c2ce806d22ee0764805909b041611cc91081690efd004e7e9800f213212bc84a8007205a032c0098f39009a3b5402a909d0426014c07680b480ab17ec8da4053809a3b540008f85022a002484b84e100ce022c00c80cb10921d4490382d300a64234298938509e6427a026c009212e006402681592135013607480011f0a0454004909709c2001c816808b0032032c301852d236a427410980530ea1004e0079099000e40b40fd918a801f12bc0049097000e40b425984b11e72424c0fd8c5c800f00047c280190196001c104800f2132015407c85e51e72004c849804d095e3ea40ec823b0f4e481c03d80b7024901ee00780551e72004c849804d095e015c2098123089d013600780551e72004c8498007213217942d98225009a018c03080671fa63b5484a9395033a18141699547211a427c36c88f50cbe2bea026c007001e42642f280f90012425c271820901160064026922503b2003c02a8f390026424c06595fe809b004c849804d1fa6022405b9547213e0ca403d908c816f003c02a8f392132425405b8d5308ee030c9ca40b78012425c20787ed001e589c84c4089801e015479c80132126001c84c85e501f2082400c80cb0f4e08ec0ec95fe809b003c02a8f390026424c00390990bca03e41048019009a423404492070f4e08ec11f81d90dca0cb41fb408980023e1408a8007003242a203dc00f00aa3ce4009909300ae0cbc84484d3265101360008f85022a001c00790990bca03e4004909709c6006403d851d009a1ffa03dc0011f0a0454003800f2132179407c820900320d1411f87a7009b481c8544013801e015479c80072132179407c8009212e138c104808b00023e1400c840d096200f476a9395002611f4238909b212a06741698fd3211a018c18f87588027005c02380f90a321ffc40087e10f52110411d814503b2583c5a0400f801e02240099093000e002484b80011f0a01ec05b8f3901d612d4796876b0ece1da49039331017e3c6c03090951fa63b54277821d009902de00780890026001c1048009212e00047c280c1212a02dc35c80e5240e02ec43940e58112001c1048009212e02dc32886b88183032c3ce801f09a249b42d680b2817f02240049097000e138c104808b00ce02dc931407b80f6003c00490970026424c206800700023e1400c900b0b160be43cd87a1240e1fec98684b508663ce4a538ed511f247ec7e9407b80023e140099093008e001c0049097003201ec805811703b6162c060814a80f7003c2fe800f0112002484b8013212610340008f85008e001c27182090116032c03d852d0a6a12bc277909500ce02dc3bb9263240e1f843b484411e5a21cc79c80bb91f2117205bc0f101ee02ea03dc0132126002484b80011f0a006403d821d17d63f4c08a8127016d01ee047800f011200047c280132126011c0049097000e138c104808b003202fc03d80ef01ca3b540308777245601d443984ef0a9611b2072c0e51e721b5c00780890012425c00384e30412022c2ce88f9247214a47e982ff06aa018c8ee908c81df03dc1178231211a0db466e407b817e28cc03d80f7046e42341b68a0080f700640098917001e01ec50780890012425c849840d00023e14023800709c6082404580cb0eee498c3c187f70296044c08a81d11fa6161c0ce84910df621ca072c00f0112004c8498009212e001c2718209011600047c280eb03c212d403d811a817f02fc04480011f0a004c84980470012425c00384e30412022c00c8ed501e247fa05fc00f0026424c0049097003202fc29181f51e7212d416c819d12fd02fe06588d2801f022400490970026424c00384e30412022c0008f850196426c05f8ed501de402c04780fd0b0e003c10e82af08e6425427780e5020e0f1415c4107a136004c8498009212e00047c2800701de402c04584e30412022405f8ed5001e087428640fda136041c40280011f0a002484b80070026424c04584e30412022405f8ed50a9e178c20680190196170c2b7881108e61fdc84a8491095e12d407e41078012425c003880f0b8503f61e6926c81df045c0ed858b2b3e030641682f8811303040008f850026424c0238009212e00640448ed501de425443984b681df13bc23690910c920cd484f40c3833a426a044c0b5064e4242029c6e90dc61c32009c0011f0a014c7e98f1b232a1d8400995eb1da9004e0298fd300023e1478d92070f4e004c00c8089018256842ef8009212e032c0838f39099e464c296852f06c613cc3864089800e014c7e980011f0a0454004909709c6082404580190ea2003407880ba80a7002484b800709c6082404580011f0a00640298ed5007203c4044900b043a47fc058c08f01960c8407284f3213e0cd484840899daa) (q (ReplayFast.packedGroup 6 0x53e0a687310dfe04d41d09171170105360ac814f0b5a1cc437f8135074246e4333815b027e24dc12c920b1f92482497e814c82b7275cb0b89de82b3053c2d687310dfe04d41d0814129e20964a85920a829f1cc437f81350742053c5ba866916fa126c157414f828a050433482af029e4d14521849b1495053e4ce849b1349053691c860c82972c7c0a289f48267052c1dd85ab0265052e2d681328293005c5be4137a496323a097c545141904a60a08e34824f48dc64741258b4e174a091c32304da4c4203bc72500ed046e4a688d9022f0f8c0e783f90696030a089c2811f79041e20b845081fb054414f40f3857a4a32077c03b23fd03b645184aa81cb094c12140cb8c760ec2061c37507f646dc86791a709d608249ee40c186b6152205fcf65086a181c17a40778cce01da05dc38725520adc9d040b785120d24187839b03c2213a05ad3ff07fa3452058c5591d7d028e54e895b1555008e0118a4c811324c4544814115b1021648989d480f7587c5d94075a8260e52036c04110f500f601e8a9c80ab53dc7e7404f95122b6436a8e34809b10cc157404b870e058a023c41f1641010e0cb815e807b195462240278d82523a010c93f2341006609f813d162d004e14e8222801700c400f82aa801302ac18d4007a90e3bb2000c2af00024264005802708da008484980131daa001c81680cb0902426c301854b0a69000600490970042424c20680011f0a004c76a8039003203d423f85bf007a12c49e5875b0eba177c31487f50086000c42295f52139009e010909300263b5400584ef2132009623f82ae8043009c01290990016004c76a8afb055e120c010909a804f0094013800a804b4a04005401380160094003902d0196014404181991fa600047c281150012425c009909909b2022c00c954705a6427c846832901f61d441089090804b00047c29093008e002484b840d0026426425880252136153c23e84410fc61e143ee878b2726161c0058007205a00644b68d19033213547e98115243a488484e81d9043613ecb0785d4804b004c003902d00023e1406581a522f64e5400d8f39009e077c413900a8027001c81680cb010a002c940800b09de001c81680131fa608640cc92c88027426c8498007205a0b4483180131e72012c7e8401380023e1408a80630012425c2068047000e40b40458025002a1d343ab878d002500960049097081a12d40008f850a9e011c0268445022a001c8168019050a05343bf80250f0d01360008f85000e40b43f287dd004b1d5c3c58013a43a427430b87748017001c81680011f0a00640058013004a01340cc91652126015484d854f131501560cc8494809b009476a804d10e61334003902d0026009476a804d10e6425423d909b0c0607ec79c81d90a5a1ba425084c0809b00047c280390012425c84a80192a25009684a8009212e00047c2801921320134a4f87f30eca009476a803921c1009600981d9009e3ce4003902d009a00941279394809b001c816800b03ee354a012c013000e40b40ec804f1e72023484c800b0432013407a8024809b002484b9095293e1fcc3b28013000e40b40ec804f1e720234005821900023e1400c93cd004b115c76a401380164254003902d0012425c0008f850032004c84c802522fa3b546a9803901ea12da012c007205a002c2ef81f7002642640049097212a138476a8d530049004e003902d009a180c0058013000e40b402686032136002c84a81991daa014e23d82ae809b001c816800b0432002484b9095081e00047c28019019645f412f8ed5033600e484d815908f63ce4a4f959523161fbc3d790930fbe526c2a784af077615ca012c007205a002484b80011f0a006401c80f5007a01d484987651006146425784b318ba3ce2009c0012136001c81682191f0a00640bc945f274246e48de900b0b4a24fc48c8c11036a1592007c5a90ba5002e009800f00023e147e981150012425c84a840f09c2019c003902d01160134a4f80250f1a1fdc3b493db0926161c336800b213a162c805805303b207b479c803f013e03b4051874d211a0bfc13482db25f64222029c007205a085c10980011f0a0454004909709c2022c00c81d1003645ec84d852508ee424c84c82d3231602c484695e31e71002e84a8009212e103c2708fd3001e013423280250f1a1fdc249860f27b6161c3c987d90ed247e4a4f8007205a032c10d8053001642240368055212201ec80581d12bba006c0178a1280f70fcc3468eb90e2a1902036c1d900f601b4805407b83b2001c81680011f0a023c0f689fb1e72423401f80ed013d01b6003902d0436032c005908900023e1408a92db2121014e84a8009212e103c2708fd3001e013423280250f1a1fdc249860f27b61e4c3ec949f002600047c2811500ce022c84f86a10c7a1a7c1689063008a1d3413780530b1a402a02ac007205a086c065806c80a7019c0049097011600047c28115081e01143a68007205a086c3fb93db0b0e032c848821100a60154036c2631ef617e484c8477213501560008f85008a47a43b48007205a00640ec81ed02923ce414180a280a70fcc1f683c3276a074c00d86f8804b3f4c0008f8500320092026c0011f0a00643f79195004b53fc84840139fa64254004909700023e1400c8ed50072004c029949e8027004c0008f851daa) (ReplayFast.packedGroup 6 0x257471c80b902b20374622415992ba38e443e85a512ba05620adc01d0b56056a0afc5ad14d5056e38f895d0e2e00840ad8eaf1d3a19f4809415b803a1c5c38f895d04d9008633287170e3a38e40108eaf0c1e1c5c00e86650b4a005c5be871d1c723eac38f914918a50086010801d0e2e03fc38f801702b630845bd83750b5a422c53c415b8e2e00742d28fab0e3a38e438f87090b4a056c0af8c3310de300a0afc60f01b9056e34785a5002e2e347918b5c82b33084619886f02a716ac60140ff8e2e2a1a010c5ab003b008400e8ff0815f142c3e34021815e169c01040ed80061012073c6ff201903960018402804300840578717003a375c6cf804d0e2e52242d48a4c815f1c5c00e8fab015e375c6cf9027055d02e6304860f1d3102be38b8dd70e2e008438f8c250b5e4f9452640218e2e005c5bf401d8e2e299a001cb3f00064f0c0108259049a31bc05c80170dfe0f441e9815f1fd64bf420080e305ee0074a0182d30af606aa010d3c301ca1694129825b00421d143a1852702b500860728253000604cc2d280b904b651c400b86ff07a656340e8801b005e02cc255893f0042008c0e59409015e114c4b78d9e804704cc01140e581ca3d840f780e50e8e32e419e88fb000602e409980172336057449f86cf0cca1582072d3c3002e054c00181330172039c09d833701ca1d0c37f83d303da502429540e7a52604cc4d3856b0afe4f0ca3883c3002e1ccc1f9928902b2097c0db815d127e039c07f832b1ede3e4c7608fbf00c608441938e4507da1f543eb922b0f9e0b64626850906a5000e0a68661280a17e433486670a5a4aac00180ed029a1e7ca0240ed834a381205cd3f5017255a40768717029a17e43a240ed829a15f405c825901da19a40a6852d034a000c13e8e0481db02e412c866b0d6228e405790c6817304cc33281110cce38e405c8259048a14b41889497223e440423492b7000218fc87640b98cce199409980b904b605ca05cc667026619940b985a5049202e419c911f082a03b219cc619221610020fbc64303ee3cd47a241e98e8a13fc3a1415f83d251c4201404182be01020f4c1e9080104fe49b89d9027e2d3a18fcd2f0735030e06183431c55030e1a280c31ba246e405882ae8637187436d40c38186388418f8a470b520c6c70a431f81860c7c71040c38b5a0f0471c8a47018638ec00b8b79183e0dd41cb813d28f62682172c3fb236e13ac1f1837507ee0fe486791a701ee082417240c3867233b460f83e3002e2de41fb83f901ee030a1a1c66706890ce61a283390cce38aa19cc01716f20ce48e98ae286730ce41a2866925d638dc1128e21068a0d0c0a6855928ae17ac6cc85a71a950ce619c8345826638e21a1c14d0e2e156415783391c4219a44648e36867305342ac801716f216942bc8e15134254d46e8432fa4920cb621c82ae863f0abc18d8e150b4e37449b48d9886370abc7298dd082df125c0b741af859606ba099c1330e59045e9be8dcc80bf0b6c02f4087810e045a061c087018502f604380bc862b021c9384313810e1f42185c0870d7903be04380ee8613021c9124303810e1ed217cc08712a10bd6043836685e7021c8ff42f1810e1eea175c08723e90ba604394ac85cb021c9ee400d810e003216fc087265d0b6e043874c85b3021c3bc42cd810e498a15cc087102d0ade04387768557021c3bd4015810e005214fc0870e9d0a5e0438f888527021c8ee428396722d22093c12716e909d62e58684805306d40148ff884db16ac1368d9e84df2b9c721826f1c62021c1a483f7109e081c46f82af0dc22ea469180f90a121a3419a8d9f24c6525c88f85db0ed20b5c2438e1b229a0c2ca5f87f11bad09be7218ae7016e29342d685af1c4e2b9c7218ba31b3d09b63328e310cbe077471c4269828a0e62133d4eb1c710946399821e848708ac520423f8cce26b211cc6671c2508c610f86671cb108862ad8ebe843f372c0ef8e1d2c9a3afa10ec6611c9508663308b86841b51ec70e41319ca22e6c67f404b809604c432782cc83bf077c106820f94761ca2106cbf50e59077e0ef8e1c84171b4471c41df9e86386a060c1df2c8a0302100c01716e507de3219323060a41a20e5d3c3039507d62138cfa83a7563c0e941e186ee37b40d6c5112a96109c40c81ad0db5077e12880a785da32e445380a707aa087c02041dda74e0aba0edd2f91a21075e203908a83a7196c71c41c1861610f433b41bd96ba279c04d8a88836f3f8425641b388b60aba0c0ca09055d05d617683d4811704fc49b408782ea233c043808b0fe222f20bac01702ea16a4425417590d22e9c45e4137826e2dd20b6c0910126035406b953282d336b45ba41638126109205dc0bb0e85058686290d307ea40f20afc36b1f69056e10d845e82b3086ca6d40cf819e499a00cc911003227bc0a089d2829b19a400b814c829f199c5bb414d82b245c45c0814d2962053a0a6c14d029e0abc6ea86671c5e10e43048cfb1c324dc42d38d9c82b3199c0ac814d237230747f593fb152505660a69364806311ac23680310ca5053eae6814f237205349b28c1e829f573400b8b78829b0534ae68dd10e621bfc09a83a12b9a05345bc81450282291c9a289a0829b053439886ff026a0e845b086671b9e3fac44d8acc829b05340a78145028245c452793451351))))) (q (q (q (ReplayFast.packedGroup 6 0xa460998a7e850704cc573427d82662a2213ac13313cd09b60998a4c84cf04cc4fc425f826628f20bbc133118d012e9c381770b4a0e1c38f804b07a5096e09983751e3238c212bc1331c7d056e0998ac5176d05660ac815a84a70e1c38342518e0e095caa694472a9a0bb42d0424986de0a4207ed63501f909162c4855e84872e6428b400380064baa11fc56d2a9908e62d4800c846304cc7054221a692336a10fc66108d508765e082ae843345c42f89404841b112c0c041f18b4a173413a40bf817e33c433481f0817f0abc05f8ce9041a33ac1108cda841f3a1c06140bf817e16ac66940bf841a33ac1578435202602fc677420d8cce07c60998cf283df1694006415f807a4bb46224131869a0aba08ed25906023a1208bc6b10e8102c62d3800c80eb1da40af400d8162339c006801700ea08345c24075802e003409882511c3a19a45c580750d2a086203ac00d0262086409882511c3a1c44421800d00ea2c6c09886691716094470e942502621c6c00683df245a2ca203ac017001a07c45c5813104a2387403a89f7150901d600b800d03e22e2c09882511c3a0f8c389807525ba2dea03ac017001a01d459481f117160bfc09882511c3a1c4c33693eb103901d609882511c3a01d4806870320221a341fd4075802e00340f88b8b0262094470e88a116f500360068131041e094408c8e1c801b04c43348e19001a3064107813104a2387490d82af022e01d431586f3023a206c708411d94a604c203ac075086a10e42d78d84822f1a544768439022d00360f783f3072201d49a9813100ee07bc10e811d001a30a210ec11d1336087446e8c18843b07bc1f9839100ea4d4c03b8130823b08340988e1d04a2384a006c37507c6087446e898d23de469c1fb83f9236e0c942dd85e3023a003210ecdcd190a26aa107c2390261083633381308417546431741ef8b5a01d20e7c68d0d2a099a03ac133039e295c0f780751b4e3794100c04d2491074628782ae80eb16ac03a41cf839e01d490d81d10cce30ac33082af185a4e9c2d58bf683a307bc0f8837503a229548458de283a30744100808703dd080603a820d039d07be00b81cf00ea04cc5c6921b163607bc0f8c1330cd2386a0e7c1cf0266269c11f81cf131a246c00b832f126d073e1578a41002e372c2b18201027a05f41ff81cf0162090c67341cf8402073c0be801702ba02c47bb8b6d257e07c475d869722f60ebc31241f180e24c7c92993d883df02c459a8b8b0cce19845c28b8727d6087a0efc0f70525046608c82e480eb04c43348074826304cc70d407580ea04c40ef81ef026639aa0f7cc9f016233f452a8233285e08c20efc0b119ce01d40988a41046607bc70e81df0a26082c70d964d0bdd07be119942f191907b61fc82af0a260c6a098c075016233dc64781311c9207b41078e5083db393c10f8d97043904c633382a91ca101d609881ef03e204c40f780751c9e02c467b801716ea021c10f413183da01d40f780b119ce08cc8d883e31c3a077c11894050a260b0203ac1ef03da04c4058801716362f3c6148c31046601d46178bb107fa2a541a0805505ae50744e1405587a20f541b981b100aa0e5203ac017163602c45e78c3104662ec454a900d07fa0dcc1a0807483df07bc098895d1c3507be0f6813103de30c49b38e6a83df02c40f78cff26ce2f3a0f7c1ef048a0f8c9b391b11ca109161e08c3283df077c0f78c29186608cc105c5130ace17ba0f7c1df1c3a07bc9b38e5b1ca2144c370834106922bccb2288152c2a38e20f7c2a91ca208cc009884f15e507b609889f303da4d9c52b41ed826229540f7821f03d907be00b89dd13e602c40438a028263290409881d18162339a098c133070e04c41298e508263091409995d31c32074470e80b1070e08cc12481ef201a46c41f383e507a60f440d882d7041623bc73386910cea078c09886ed0c2618540a1813906961a6c175425387a64154ab541ef95e618a40f742499c3a09245798aed0e3619ec9168aef055a1c441d142499c3a0e1ca86824907a60f4482a82d724b655ac73342499cae3fec33d8e54848b005c0998b8d04171c6c82f41d19c3a02c400b81d116ea2ec459a41d18162082c8e981d1176220c47d38e48841733fc5d88e5083e3199c72441ef8cce2bb20f6c66714a107463338cf8839f04f40a08a308397008459f40b18266386c11c8dcb055e02c40a641c785423c3a084c1090bee45b20dbc10909e64de20b9c1f12aa9057e2578f2c82b3056434f868f1d3d056e7478d4d1d2105662e88e9682a70f7c2af41198e22182406e83fb26ca0f8c8f783f9039e046435486a702fe003207fc6950e221cec36d8739042a210436e833105d102ee1418b7481731d7c592861f12c5021e9f58086815f401c0bb871f0175029e32d820b1a2501b60ba82ed014e0c7414d95f906c2023c03640a7811a029a036c1c7038a01b203dc5e9015e1412010c9db002e1c5c5bf89db00f6008405c954b084e1c5c00e85a51f5603fc2d69657149902e600e8717050203fca1085ad149901ee38b871d1c7203fc00e871f00f63114ad2815280f703fc00e85a50e2e3eac38e8e390e1216ac1ba807b2b4a422c0af407b90fa36e2010c71f12ba008400e85a50e2e3eac38e8e39002e1c240ad86d701722e845c68b7b00f616ac99e8b5c8173) (q (ReplayFast.packedGroup 6 0x2487d8113090e08fc12b41c58b5e0ffa089c48d21f610e2004c23908be095c1768009274a403445383d506e61acc35a81c50226132a004c5af06aa0d34229835b06ce0bb41eb86db173a1a341a0800910f5117e22f85af06a9117e19c853b03e6457a1b3c35b0a220d320afc6650472314412b85af0cb60d140af83fe82df13c487a415f9e461a3c221415b869a106c08c836081ff16ac2909209002e12dc12c85250a42482400b834501fe118c0af816f01fa056a0afc5212412005c1a280ff04fa096425b85272b4a144a07fc259096e148490483f327f60d9c22f815f02de03fc1b5415f8a42482412c936502bd149e20393fb080114961be93fb16f9148e160809b082109fe12c924a82b709fc0ad452188fe005c12c85ad02ba16044748fa0873f43a423a90f2870b0e141cf447f8cce16b423f451f9d7611d47cd447f829a198400b825907e60574ae48f9908fe3e7c2fb86031e523e8c9758f771f36139c104806708ea3aec91c82d305a20b2c7878f8b1f061844000447f88e200947cd82b51d7509662d680170806096423f86690b5a005c201825908fe08643308621115e248a28ec14504d9146e00b84328a330b640a282908a2b15e40a645138746397c1c443079e9e4324183907082ff3f8c0bf904089e343fc2c5901e897312e4266448586820d8c1af80b488cb13c479e41f388ca0d420adc15b03e50abe24282ae88b31164157447188e20aba287c515055d11d623a82ae88f311e4157442b88560aba286c513055d142e2ad82ae8a13161c2d844f78b0e4742006c5a30019127624e800c839b073400644a38946003227ac59b001913b62cb800c8393072400644e98a8e0032025d50d0095029e33380a681830074060412f843204ba013c8b1004d139630c910a862b018c18a43858c520e1226ac4b3275e4162263c68f0b4a3c8c0064481868a12dc24b88ec87d33fec26041f3894a095c0f983e888ab130425b41f384ae129432d81f2886b144420043e98cda056c1c983448767454c1dc416982d204cc5ba4055828a0e4423b823307fa0d0402a82d705da095ca0e83450cb612dc92d905b06720084ad3432f865e0fb21d6d36508210cbe1e483c506572a449d042f7884e1154157427990620d1212dc67b068905960a98292822f0ce41c483e90635028e21a82ae803b0594051811717c619a4332801d002e095c25b8f79086608de25b8289050507ce82d84b682cb059408b851e82cb1c7c32f864b055e07cc00e8665022e005c9c386e30cd237144c382370596059473880810d75007600e93ed0e3e039c051401d822e0074332866906c6095c25b87430d1a520a11bc017096e0d9c17b936308c508a613c8990814719a40518257022e00749f640a3802e10cc0518665096e4d8c19540a389aa028c33284b707020cb408b801704520e0408b8add055e2b7c52e83b884530e04044892d0aad028e26a832f0cca12dc1d6837701463c6416040a3865e0eb400b866509aa197c1a281170dae096c051836d06de1c541bb8481246e53849a18237046a08a41d9915117aa1e643e643ad802e13541d6432f89aa005c1d7832f139a131a26ac2af0cca12dc26a90230635135625b84d526d6005c21985d9017d135681183888657096c19543ad875a0ebc13e93f30761120613e81f1a6ca0b0208bc5ab0432045c1ff4157a5da0d1208bc117004208642d2800d04ae1234240815708521d020abc2190b4a003412b848d0cca328425b41178d6212bc2d28021022e4f140ab81f0899b1004144840689970e5416c43d7871e0f5a263c665096d13166e68cdb2362097a261c11908210b9669182ae848708cc12140dd8cca474c25b40cb87c61c4c1fd80dd05ca0dd406544c18cb60d12099c13329f512de0998e30839f04cc0e7415f8266057a0e9c13303a5029e09980a6837b04cc0de426f826609ba023c133008d12ce09989a682d304cc0b4403d826600f2051c133014502260998088816b04cc05a404f8266013a256c1330da9107e099841e895704cc33744a982661baa253c1330bb912960998bae893704cc2a144998266509a24bc133129101660998058862304cc1884495826619f2241c133093112060998faa879704cc1e5447f826624fa23ec1332b8911ee099957088ef04cc497447382661caa232c1331699118e099886a88c304cc428445f8266218222ec13311ed116e09988fc88af04cc471445382662432227c133121511360998570888b04cc6eb44438266390a220c133184910f60998c96887304cc713443382662dfa212c13318c5106e0998d04882f04cc68a44138266363a208c1331805101e0998aca880304cc5ae43ff8266367a1f6c13319b10f360998dc6879304cc6d743c7826622e21e2c13314550f060998a60877704cc53e43b9826627421d8c133166d0ebe0998b30875b04cc59043a382662dba1d0c13317b10e260998c14870304cc56c437d82662c3a1b7c13315fd0db60998aaa86d704cc58843678266218a1b2c1331d110d860998c3c86bb04cc68b435b82663ad21aac1331b910d4e0998cbc86a304cc723434d82663a321a1c13318a90ce60998e0e866f04cc63d432f82662a92195c133178d0c6e0998c8885ef04cc44442e98266221a16cc133176d0b060998a9c855304cc629429b8266282a149c13313f9) (ReplayFast.packedGroup 6 0x95c0a48413091a23942604149828a0f140e8804d1d0102460488230815f012c0574091802e2df403683bb04020f3202cc0bf005612dc0368059093208c424a8e3480b301b402c83c50826101c59681d7066d016603680cb012201640ab40cb877249f41c04059850a0a2c036866d01220d1447695a52bb210bc02c825f02ee07bca8e829f0f860b845b1835906350246adf92512c8a121c2d984ed0196141418d402b80da005c009809105360fb41d8841b082e06b4015836d00524d44212402b835a0a045d5802b0619024628d8017012205d208fc3c10b6615742f440e784ce0d8402385230a2d0246009806d01ce0ddc08f908b0121039e21e802981ce06ba009c1ef0052004c23981488027005c30c806d00420a8414d847707da109400988d12c160db20a4c51b005200840f7814900da05440d781b58526051418d41af8c320944438822282a318641cb839b06e60a04128954b03ea0c6a0a4c51b002e18640368021054223440a483cd07761264b05837c829301b400b861900420a843a2806d11a207bc2d985f30b1e121c88f868d1752101c1dc838109363c549244029802e10cc036826d03de11cc01441278e3e25c4383411f87820f140f083ba819714142c981b504bd02466e6841303c208c2036c07b0b5a005c036801d0042057c04883a319b6373411881510b12091408f409182be08e42d785ad0082024400b807b00da0524010801d1166141498581b90916095c0e2845b08362dd40658137024e0f6c09a81470e8607a417886c7048206bc00041c58472024403d850b2b21057e020843c80db010421e83510472024403d806d07be02fa0a4c01d096607140a4815f16e9071666d8dcd046208d4a4a415f896605248608c8e82a33734288823080f716b400b80410b5e100419b83ed079205441aa801d00420f3403d8311048901ee2d782390b5a005c2008041066e0fb40a88355003a0f3401084132496051c1bb83c90122101c1b39313109e12dc2c481d30bce01ec9eb4151a46e0ddc742925902a60c04203406d8e7a2c3439e86ef00d902461378090829312cc00e801726ae0ec41d384d4820301340e240cb8b5a010420d8c8f16ea0d94989855f06dd02462d681f3047101b68af858f0e7e1a34a6f82568083055402085ad0201010603680910c32054411c804102be032c1d0871305ce16b420d40cb847201040af815502a214ec12a82a90196052212ac06d04aa09e632d827882bf055401e825506ba0d6c1a485af05ca0d520aac66500d9054600b800900da02443328151039104ee12b847d072502460048b1880db002400b8239007a16b409d8255096e0104048815502be18bc144806c82bf1bd40af839482ab010400b85af052a12dc24b843b02aa0fb21cac2d90512132a048c5ad052a12dc12a841b01222dd214ac5ad00120a5422084b704aa397c1ca43a7886a2df21cac5ad00d90d9e20084cd07290d1e34f8df307250956004828282ab00241418091812216bc0aa415f8c0e1bb417341558512433c208843b041502461c38239001207641e983d103620b5c04884b70512082c1d388b3087610fc21883470fe2497c58c84e3013e19b4591409184720244332844281230e1c1a483d307a206c416b87f1074e121c25b865b068a507412b961d223d010604883450b5a010208fd313070102460488231007a0ce438885ad023d02460048381002e0e8c01e8339047216b43328dcd096e16dc0488d951e310106004813b0c3e00f419c82391b9a16dc004813b0082121c341868d0e722e3c38981b127420e22020c03d04720ce46e685b70081047e6e68239007a0ce42db93b8820316bc11c803d0872040419c8231082616dca4a82250805040621c806d04724d5c076d3450965024600483811e320dcc1e9406d847216bc00b8b75007a0b642db806d16fa10049ba8017172d01b633284b7002e0e8c11c853b0b5e100400b83a3172e4dba020c4730b1d00f611c8009003a16b409d8367090e0104381868904aa1a0c34683d700da057c1e7803d01221b1c36283730b5e299c239801d03b214b4188810101da3ffc2f785e90b16405c7659025023e0fd40aa4101844a0904a1c85ee81db005c01081ff026a1d142d985e9072e2e5a01ec5ad003a1a2416b86830d8e1a3423983412c9e45ac2d781ff007a04d427284270622155436f823080830f4402081010b5e03b21ebc36506de2ea420d4101817e002400e85ad0276005c0ba4041801211cc0af85ad004201b409d801d295601041b8916b020216bc22981ff05ae0f5a229c473004206c421b859087af00f474184e480831ec48328021001216b409d80410e850d9e239858f04df16cc11fc0210e89072605f817584de10ca01ec345003a005c25b848127de0b0401e82a9229a0e820afc009002e16b409d801d0cb656fc2d784b7090e0c4424184b90c6101b62d693a103920e1c3d8871f200e07a479e40098b5e16b4004806d003a057c11c8175096d071628593d682eb110c1ff8439088a10ec827406d801201b412b4113944e1042047c443017e228422040098b5a08e404781750b5e023c004815f096e095c089936b233e4e8421981c5091a130c1f641c58c1627b2089c4430b5e00240af84b70226095c34881c5267a0f220e2c25724220ffa089c175011f10e40e281b1011e))) (q (ReplayFast.packedGroup 6 0x4e0098029087200ae13f80028053005c00e8b7500524fd407f402984b2005c2d681bd00bd004e28d806d0006005c0148013096e48dc26682890195004e00e8012805304cc9254003803a000c21e802b03de0104072804b00520d941b783c10836026c80e82d725e202d2014c01d088610f40728029068a19ec01e4029809614440148fb304ad012e21e80e5015d00a601581ef087a039400180410a3600745ce90810d1a039c25b8619035a54a488f82810546121c251804b1f3a0d2427481270051039e44d80ca816b00ac0f7843d0082043a057c02b03de10f40208003003a0f3420383c9023e0f12025c4170536106c1f68bab06d900f600b8003087a00ac0f78041021e146c025803d01ce0e8201ec43d0082005c28d8003003a4d9425584ad08ee144411183b2805700ac0af826c805710f401581d9003a02bc21c803d000602d2015c03d000600ac05ac0b502260a0c1a480be8227007422140b5807a177c00181d9003a02d40898511023e11ea089c1d9000600f42ef80b50046044a05ac01d0169044e01e80030226101c08fcbb107d9044e00b801d097612340e482568057005c219802b088102ce0e884ba805710e401e837503b200ac1cb405f8042005c30c88d1038d00f6072843c8053433c1604003805210f4001803c80ab4d941d0403d8012005c12b801d007a015497882d700be12aca0e825a80bf4bc416b93a10362002400b843303de008419783970166150437a8e350d1a19e425a84b10e92405408f4055807a00240f7810f002e10cc00e81130956015402f4113802e10cc9b28440807b00f40048508821f005c0b4404b83e60eb201ec01d0012012c12b810f007900ae00e8017095600ac20f410f891a030434691e51e461152060c0210e8211cc214403d803a0f34015841080530bfc00e8017087a10cc06080290bbe0162014c03d002e10cc01480172a1a10cc25b91ad050220541a08485021e4d942088b9d06c1043e0998b9d03e5030680080c0815b3cf40f482ee814b05bc357847921e2406c2c590ea813314b425795e7021e038c1b882ff04f5023e28f8f9880bf002413640479fd600fe00b80090866026438283d3036200fc1368445281a02fa01fc08f007e07bc02f84b704ae011c04c870523960d14219867b02b5026602f84b7011e0024013803f03de10cc02380990782373493e80b107910266004826d096e02fc12b84330c16046411980a50b66026400681b12b961112052c233086617b4052814506561102052c23308660bfc0bb8389070e4e8419583fd07f20f440d88143064e0f9c16b81e516e219e2023c03f03de005c1a6804700120294219404786ba00241488163065500fe00480ad0362011c08985ab007e0a441ae834d0676058e50d81c4807f044c023838707a20b5c004805f096e023c12b80ad036216ac82d86a5095e0bfc0b1816d04be05dc6e680b3098a3f3c11983e7007e21d48bf416d8226009c023838707a20b5c02f84b7011e095c05681b10b56416c352860b0cf2123c36b82ff11664d242e0873708ba0fdc0ef83f882c7088420d4113808e0e1c1e882d7015a06c402f84b7011e095c00482ff289e0d541f6905b0d461a9400b8433078e0f140f9841319f6078c0f3839b0092089c1178fd8808f005c02340b384be336c19d8dcc808f02b40d8805f096e023c12b80090866011c05985ab02b609542db932b0b2102ce30582552656456408940ad8012017c25b919f274210cc1e98373072e011e023847702320712052c1c504a9023e01393c300120bb4b2888a7201a0f541c7808f014a033412483631b19029645386b327862a0441280a52bf1023e35982ed06321074abc8369016613d2013c009011e108c17683d1071a0e3c453965109f20f540b680a5004e073405980ad02c502ce059801f2c49009e17683d1071e229cb2884f907aa009ca659169093a3632052c2ed07a20e3c1ea9651019a0294a6584a3112d023e0478257002e06e2047c44304ae005c02f84b70012182c219808f067207141968e34811f0e1c0ed405f8a36002404782570462017c1f4829080bf199404782570462099c134838707520514845942124925474a3386f50de20a04024842703b63af41ae844f068a11f447286412bb2103402f426980120eec1ad942124923fec14084271d7a0d12133c231011e095c1f483388463023c12b83910cca06e60dc8230811f0e44332950d06a210cc04782a70051023e0478256846308c466d833911420e220dcc009086608d40a29365072e0aa40dc81d704ad09569b28342846b08d41dd4251850209a209dc257068a04ec1a38305239909161cc828105ee552a120c39b1c9a150211ac29104ce021c14d422387224d945d88476805716ac0154201aa9612da0fac04d11d507ce20981450789071628c833883731bd41b9837503b60d0a0d7c2d70a810626904852082eb434423a90d282af0df4286836e82a33f8c87e8189030e3b9c8cc904082934d8c25b413b82760d1209cc71d0689024679094ed05ae073a015c017086607bc048802b096d02461ba806d012204e484583c4827302442ef90cf0512016489b825681230dd40f785df002e01b412f8cdb02ee104c05b90cf072e01642568281051604e412b94e50c1612349ac853d05ae10bc25e831c8057024403693650056) (q (ReplayFast.packedGroup 6 0x111401480130b560ffc0e881f480530024136402380120ddc222908b04d900869a78357074900260018009268a0082004c023001210f49a8802300060d7c004802906320b5c9308405049a12cc860812d022d00a600185ad00261b5c2d7829d2812029c05582572a9600a49568194804716b40118041007a00fc01e825702be004c36b802303a6055a01fc65b00261b5c1a2847d1d0e129a01ec15f06ee004c01181d900060fcc088803f0a1a0124122850b2182051c01e85e90bde0a0410482e32a96109c157404980260ce40488388807f0d340488360807b48dc0af4023846e00f2009c44326d6000e03d84430006008c1b6851b00da0a6c66d801324922d1ca1084270c3612da011c51b072201b400184770026492c212950d00a9000e036851b0006008c024803f009501260118003088a146c036804928420a42024c06d0046146c222801328420e6c23083b90282213c8a6805906924c4c10382d7061e0f9418f81cf012e0c2428388f0807b46b425b40238a360a04011823700da004c28d844500060a0401183912a96109c71a804f04f21462011c0030a3601b401f802302ca0a42011c51b000600fc0098445004605148458b2d1c6a1bdc19b842714520802011c0030b5600fc036805e8007000c036826c8007004c00184af0a3611140368391028a492492584270736422c140804906f60de404e954b096e02dc218828303ae0ba414f876b0142145c0114013802e10cc22280130dee0e5c036851c804f142c00ac32d182d004e036851d002a01b42a9802700261572013c015002e02fc9b284a90882004c1958438804716ac01e4015817e01b40118089004e146c12b809501361a4400a409b965a0d4a00ac1450736026c1ef83e505d2422c924951d28ce150437a80490ce6103494d801523fa49ac98086f1202a070c39c409d869608bc1fe409b8e761bc4845409584ae0a4414983c50cfe02c2013c06d04da005c03d8027012a12dc21980b70505025600b808904ae01ec04a843300f6009c0a282410505025632d847c8113095c19c807b079602240138cdb17520e02011c0230889022618d801719b601b412f8bdb0745008e03d825700da0224348809500460ba41498017075e422c0da94212492547437b8379013a1504024842d053e1b7c3e18122804702fc12b807b00da022434883fb002e10cc03d8027095e01b404d81b100464054136409d8aaa0e5c37a8ab6813701b403d80270136126c16081af25b1026e1a481c105ae4b641ec823506e6422a04ac06d078609b400b84a881130a440448353165a146a044c35d004e0dac1a4809b0cae0b5c044834327ca4e5c16c4089870e4e5c1ec905105b101ee00b8433017e01ec044923706ee00741a8811d050501ee03d8155087901ee03d8445249209b2044c08900f60254051801d007e027464740a3817e01ec0448095003a054c1a6809d8cca142c60b84b6812b007401f809d017d022605f8017003a02241d18095070200fc04ec09d0635025604480170746199425b807b27a1022600b843300f6007404492490b5a0a42044c0bf01120f0c2ef807b0dae02bc09480b3028a025405140b399f607ba057c665096e177c36b81d9249648dc0a0828901470ddca17925924823a1407b820306460d3ca68823a8113199425b806d00f6005c00e924904160a4c144803f009d01ee044807b19b5022600b808902aa01ec18d83a3013a0e043328148813b00740a98338812b0074148829300960ddc08e405980b209b2044c07b0112005c1c080dd0745022600b801d007e10cc03d833906362f6c12f407b8cca0cb425b405f887210f41368351151602fa02cc1450485012e91b81b5073500f609981368043004c2598021028250e4734402b815a02c2010c013005612cc0108dcd007a097c21b91c6807b16bc001402b800616aca1c40138b56000e0018017002611142198457165a09b46378441190a03b2009c51b0006004c2ef873302260074188802b04ae00f40258a6719b62264036825e80970404285804d28ae4dd42ab9489103212fc2a8820901d616cc0a384870912172429c8811001a1da40d894ef013900f6209850b007a3ecc260402b80060ddc015839700f607ca01ec4b70906305a015c0130226000c0f08013003a044c24188191ed619aa009c02b003a004c2d683648057004c00e801700062df4255924a802700ac00981890079004e009803d04ae012c25b805903de12348f2868d01810166036801708020164001404b8006005c2d6804b080201660f9924a8097095c26384c0807b0f240098257003a00f40519012807b12dc32d83450d1e00a2015c01304ae000c00b802b00960dbc01e81d3096d012e001825700960164203924b026a07bc246801708e6022424d9159049e06c40ff80950165016602581ef04ae000c16e8ff9270601648ad8677078e0fb424783dd203a213c1438f868097005c0f782570802123400183c3094a016433b402b8096004c0158003002e2dd492582390265012e009802b06de012c1e440598d1a1a3c09c87428097095c246800305ba563c9ac915b068a1bcc3468e648057000c00b825703de012c16e802b080216b40df8274809709640018017249609f201ecb75139a0dba014c3110db5004e00b8433002600a417f801d00b100a600981890871) (ReplayFast.packedGroup 6 0x411433690d72bf642ba040c00300421d7c876801f0cce0b4c77381812262112c7a784af04f64b9417f875b093e1ecc06c910080670004165800320e201f400f8ee700c21cbc16486610cce4324210926f0eb61d743fa8769010243b40c082bd08963d0425788e11e9e023402b91310066041c87a84090832138424980a704520cfc2348670814f19b415d825305fa53543384081a63a1d7c0189583220243d415d827706523eec7f1821121ad01f6001866121fa029c040807d1dcd020605382cb00020b448388081075211b423580e1005e02ca040c003014e45c433480af016a4404199940108da038457d90e30cce0b4c03790c901020a3c7a740b589fa1b4a040c08d0086020405c40af81c611b2037c159065a01ba053c00321fa43b402982731dce438c053866705960b448989071015e43d2059c17b1e4902be87e80531dce010c05980af03323c92057d0fd00a63b9c16990c90002010c82080f709c209ac192806721ae02bc05e80d90db502ce87e80531dce0b4c864800100861adc86b840f064a02bc07b90410332067c7f182f51f3d02be8f3922f09c21ae418182071fc6066482040a7800643f40298ee722e219a4169960d1e9e4324033804305a241c418382cb00020c9413582b3051e500406c81b322021b2c33680a7067a42bc86b827107c208f2053c001064a4af487f90d71e4a08540cc900507ea4102021c003008645c487e803f014e43b402982731dce438c9ca85c705a63d3c33482cb05a206ec864800120e2075488040a7807e029c15a8ee6814f00fc02190fd00fb1aac57d90e280d3000c34b8ee703b2007c333844b095e07ec0348f4e808715f42d680431f3e007c00b94f080eb000c07880390cce01cc22580750eb9010e00180170086438c00f866702ba16bc1c24043a762566c001872f0b31007e00b8043208201f400f956f26da054203ec0432082007c77381931f3e063c87e8043208205f476c4043802e007c773817d0322062c0c290fd1f3e010c0c0870b01c22c9c233401f802e007c03e817f1f3e05f4313817d0afa029a03ec003002e05f4053807d1f3e517c00f93950afa07fc10c86691252248c3308e870189029e00b801f208205f487e8187031a3f8c7cf807d8242341a00fc01f075205f4499939505960b4c8388f4f000201f4864401f800604140be80a7252624cca3f93950106171c7f190711f3e007c01a90e300c6060c08a90fd0bf243fc10980af043e43b2057c40b09ce0b2c169800121925834135832505d5029e05380ad85960002053c021000605f450690d7043643fc93d8fe3025e0eac33486610a023e3c613409ba07a3b3423a903a812f000c0108219045604f47bb893b16da180c369846d1f3e07f41698090810f005c04340958042336c08c8c0f03ba2fca043c0210006336c0438dcd16c202548dc921b02ba262c09e822b0bfe3dda04ac003043237643348026810f021c6ec8021012a336c11980030a1a24d204ac0871baa00746ec4087804200a466d823303da3752013c02119b63754603808716c100860018095012e08940108dcd029a156404d80291baa008600186670006008404b82250052025401f814d0ab2009c0618e251c5e4a2c0ee80b11b39009e05680a6804301ec04a80211c52009c71940ad8006025c112814d0ab2026e28685ee812f00a404b809b065a02b403d8e2e815b025c04d832d015a02d4010807b1c65026e00180ad25d6008405980b515b602bc01f80211c06226c04d40b58a1a00fc10740b380524bac01f80b50135025e9758029007e026c04b80b3016b37fc56b807b113637da059c097015a00fc010850d01863a1c6ec40af8cce373a04bc0ad0006026c0a685592912000c3338097004e2912056c0030cce029e00180951b9a029c0a685590aae0cb470f40ab95f63ca47cc80251f3d028683684271da202840128f2920e1029e12c8021012e026c1f98dcd028a2812050d06f20da11d476840218006199c050801d014e072c643802115ae026c9b18dce814718cc15040a18006026c051814d0ab205147e3809b2116028a010c0a100420dfc0554021814e028c0e5801d013602b406980d501ae231445b888500420ddc12840ad814e026c00e81cb18de0ef41cb8003014e026c0518717003a05144628ab8815702849758003029a1564b1940a380f6028a053c0a10a1a000c38b814d0ab214fa051c0a1012e29140138a2e8143000c3338661013608640e58c8f012e028c52d8a5911363fac05040a38006086404d8b2d1b9902860018dcd0cc22be404ec32d11d9025e9a280968137000c00b80970a2a2dd45b08027029d025e001885502990256001851508fd024675d84791f350226a6580a480f7199c001406da2da4aac0c0405f95f63ca4868802521ad012602489a880b33d040c04055abee0bec146404f8b5a0e72025cc1b1c524fac71240498b6e2672023c0ad0e8901060b082731d6100fe3308002807b44f48a380531e1500a6334800280470c9c07d86b880273ba4872847521dd002606f91ba8007146c0118003008e0a0c011803d05020a2425b80090026000c22280290dae0d4413681450cb604ea014c0290012552c2138a67291209b201ec03d0889000e0e58002807b0024a10826c8053000c0c48003005203f4011c023087900a6001825903e2)))) (q (q (ReplayFast.packedGroup 6 0x432c8398005000209ac0dd808302fa0af40198b9321b23ac4858820723bd00ce070817b21b21e447f240138a06003c01f80cb00264394821847121de11b495584fd22061814a0f85e51c51004e281800f007e032c02d866321be11b495586050089003e05e803d002603b4014839d007a004c076801f0b5e004c007805300b6032c03d803f0052005c05d803302164362029c04d06fe3732019c32d012a04c2007c013019600f4014800f0066011400f877509e63d1c714850b1bb1011633190df09fa13ec8738f470bc238a2019c07b007a004c4bc80ec801f4394065803d21b2038c01f807b1e820afc000833100ca0af400980c102fa03b426b80e1005205ec7f29491015208440638c1b07861f5415b800f07e2143c7f982a5003d004e01e80130b5a0392009c07b002e093c03b8013035601f416882cb0002011486c8fa11fca41cca4882f5006610ac0a54045807a09cc02d801f09de0112009c24f007a038403d803f033205ec07f82bd00a6004a03ec07702fa06ac16882cb000201f47ee906d21a209ac3c8407d80f6572203bc01700f601dc8cc803f049e03fc300821c80ef0af4acd824f1f21012633184791dd100f6014810d0079011603d804900a6093c2ef80290eea05f47ef90f1042601dc168807f033e0b2c8378f9b000209ac0228115243a0c543ca8409101a1144226854f21bd01de03d801703563b8c355807721bd014e123824f016e037415e80531dc61aac86f405384e6014c7704049848e093c014877500f6440c877807d009202dc06e82bd00250126033803f1fca084c0618459009101f603d80172332004c03bc2bd1f2101267f2817d03563e8416882cb022a212483980010f1a09ac02282da807b00f40be803f003e01240cc819f05a60b44165807721963e8407d846d1fca007c01f8029019600148778b9309b64364a489537216101de00f8663007e01241658001007a067c0cc817d0052032c03b8b9300fa047c8558fdf1eb23e6a03ec03f08d901de331805b007e0124165800105a20b4c01e819f033201fc0be807b00ee46342378f9921a23f74836840905e901de08f8331023e3f7c8798f9b218a0eac10884df024101260248ee9004a11e4872920d21dd012602d80790cc63b849068ee2807b00fc01480cb002e11b40918081021e044c9598569007a034c03b80d9057e58bc061403d80fa01ec0658017010e0344064821d007a01dcacd929328de012411c4081824600fc236807b019602f403486ff020a16b40404105842e16ac1e9844b022d020601f846d024601ec04081052b920872091c029021b0434aa2412181f60c4a08fd0d30cc6436207fc0bd002e03fc235802f2aaa07e206cc0d9043a0b4403d82cb023e0e0c08b411f843a007c16580290d96047c002866321bd047e365847100b601bc8a0411da086198c81e41178152045c88b912308e2443a08bc117222a09cc886411780b6198c88440d980f63d0206bc0d711da036206acecd08f240f201ec03d01aa3c1c3318f0c81ab01e423c913e8147555405195b6811b035419680d880ab0cb4026808c8043008402a40858042021204cc0210131000e10c80028153008405441138042510203bc0770005044601082fa821f0084280410b8042160a080c545000503fe010844881fb00849f840f18042244a076c0211ab5039ea62800281cb00845b640ddabaa000a06cc0211505035e010896881ab008422340d180422832065d171000503060108d9a817f1a7400140bda372000a05cd1af000502de0109188816b15e400140b38e5e000a057c71b0005029e01080be8127008466d408d80423352044c0211a01021e01082648103008412e407d80420982034c7310005010e0108976807707640434033810e27ba00fc03305a2000c021803b0066007c00b8ee70cc2199c236818109423d04a5d84af05fe09ec2698f4e80870b3c019403b89ae432486b806900760004192806500fa010c00f808105720adc3ad80c71fc606740cb819b1dce3e7caf59040810301f40218211040e3f8c0cd904080d301f4021842101ee0694820403b858a00ce0018669000601a433086670066555c2368afb2202035c06880928067000c01982ad011a199c330807d20e23b9c01d82d5010243d4135804321da0604207844b057a0224820819b03423f8c7cf82f521ad0236169808c8127038487180b900dd0236001807d008606747f181a31f3e04548388045034a4104102808121ea00cc135806521920c9407b8661269a43b498e92ab08d644048a1840905d501a6001808121ea41c4019826b008601f438b86610c9643b4034819d034606941698fe31f3e41048648205008a045407b8325269901a600180210e2e010c03e86610c96199c0409071006609ac15685791dce0b540c0803b08960af40449041021615140348262811312bc77390f521da103c270801f01e201cc3ad87b30fea03649ed8493220219b4a0580e109fe16bc0444081800641c4019826b055a007c049875f01021c5c333808d1dce0b540c08b3b226210548208f4f2b6e01d47cf408d80061984021807d0ebe43b400f819d034606941698fe31f3e4104864820501ee0c2c8809045215e3d6486b4081808601f43af90ed20e200cc13582ad007e020486482d5033a06947f19041040a03dc18591010d96) (q (ReplayFast.packedGroup 6 0x4344162833501de0282007c00100be001c03d802902fa3ca429680cf2bee0efc1528d7f073e004c268800e802708b429684af00c201c404c803701d24b943ad875d24561e2c3b4809f03b2044404d80131fbe43c4862821305f1004e00583a908ea53247ee400f9e9211d47a5400180f600046bf8001001600a4002805f019e0a9429684af02e20efc794819b032e001c038807b0136023caf5875b0eba1fd43b48f2d0026006400790df1e9619b4a878eff21d5006623a84d11e91004e26b822d0a6a040c7aa4001800a017c0cd8197000e01c400580af003e009407a801303023e6481d846d2b064aacaf584d7076a439c915800105be4342009c007000a017c00f84790336065c005807100f605f40578afb0896035404884af2bd601d43ad8f4b0fea015c2648451020e4b0c8758409070e136424882ef0025001e014800705de16f400c806d00f602c42254007801600a4002805f000e06ec365931d0cda0064775807b0036065c0cd8ebb004214d43698b9322d2060415d82d51e82254c02e80f280433bac76682091dc6139c0be801709e613e400f81812c523b9407c844b16ea373420784af028a124c0f5823a80374c740058ee302fa0ea4761821302d6481c00580291dbe0edc15d82c9054a1b4c76e801f09f2008c7724015833a0052003c01b05a2006c02f8eeb1dda01ec16282cf1dba00840058001064a0194057838b1dda3bac2758005075205c40cd8ecd01ee082416682970fee001c3af8afb08d6560c7948ee51dc210241c3801f0962124427b86ac8037002c014800500be0ea401382d31da23bac77682c909d60004032826b06660ac4917801b03363b3410482b701f203ac00f8eb709a214b2013c00b000a017c0be83a9004e3bb4866910720ea06740d18fe91f4a1b343c991e70d6e02b2013c07b000a017c00580af0752006477582d51dba13ac194802103360ed476695831dbe03dc104829907ea0aac3ec83ee804300a402f817d1d860084770806f0cda173c0058ee10426018c27583a903023b8c296840b095e05ac3c692070fee4e142498eb72a1e3b92010c21300c60ca4275800b0752112c0b59207270a0adc75b84cf0841006e1db800a8033017c002819d0016005616583b6802700342d783ea801700a400280b3002a006c01f8027003202d40cb92fd00f6002c01785af002657dc010937b02560af438391ab228a00b4019808d01ad00b60238048802700fc061801500f6001400d803f004e006400f8181057a05ec07080df03364eac11f86d301aa00b400080b5291a23042f28012805f0054002801b007e009c05a80190a5a0832005c07b006201ec00a8005003600fc013802d016a006400b802f05aa05ec00595f710160602018c005002a006c01f8027003202d407e804302f6579c15e8180805b00fc00a8005003600c405a801900f600b40bd80df2bee016415f402d80f6001400d8031016a006401682bd057e033c0c0402f802e01ec12582d4803700540bc80450036007a006c0a50019006e00a87bf005e05e40708467003600b4073806b015201ec15e803c8033005400c8004804f11ac236802f01c205ea00cc19d1371005603d8019007e005401380290e66030c02080a7009638bc60e86950a1a0f8c00f80cf054a4372025c09d0185010602580a6804f00a400a8733002e009a00ac019000a15f402080170032013c00e8005002a007c29695f700a216bc2328111017e069c34681350db6308c9b28b7c802b00142ac805b0029017e2be800480830064027801d00be010400f405f803200142ac805f002b373400a8e1e80bf013c00c805b86fe143400e80050ab2005ca8f8dd51c5e367419694891271014e232804880a3007408481b7017d013e0028e330ab200546ec4049803a0106058852c803300fc0208005016a006415a805f1dbd006600280b5002e16b40248041003253c400b8005016a16b40ae8ca28033001405a80170b5a012400c8003125201040288001009e434a028d395002e11a416182c703ee0c5c487404f818a18fc1fd80a68093010400b8005016a16b40ae8f968083005c00285ad016a057400180411ed2012475d80ab002e000c00280b50b5a01040ae8f690092024400f860320ce24dc9b2894a80934e5478782d105a60b2c7c18f8b13660002020c92900320f8c07880850116024a01ed0d108e2434a019c1751dbd009e0138dd8800b02f400280a6801f43cc03790de800b001400f800f007e3ca401e8041006601248b290d121860fd481d4049806601fc002801f007e3ca4007803d008201ec01480cb002e01a437f8d7f21a202a41e9804f25fa500c0d44033800a007c00780290066036c022c0cd0d8500ce007803d1d6200cc2d585688067001400f803f0066003c01480cb002e531c8a789cb126e26a4743811a807b00cc002947c806700a46ea80a7007a032c0148033008a012403d80170a162dd408c8e74809338a42858e0c808b00a4065807b007e43641f18e9f1c1a0274755403d805201ec01f8c43189202746094033807e030c03d80291baa38bcad292ee802738a46e68013013a0222009c3e3013a30da004c00925790016007803f00262bec002866300f23b8c1698161014d0016007803f00262bec08e80f9017a140c03d8029019643bc03384db00920b4c02882d10596) (ReplayFast.packedGroup 3 0x25c5aa400d800a000403d844b002e02d40ae8009007e3e6406289231d0e074409f814129e1002601d8a2f000f16b4000c03f00160ea402f817d0052001c03d8001001e007c23c80f500262bec2258fdf095e006487980090d9643c4006866d09ba084c03982f30eb60c843c587f50da6059c27c8011092643aa00cc05f000e01ec000800f0026112c57d8125003e11e47ef90f104260062006c2bd1e82007c23c8071002e00d401c803708a2041c4e380911e9605cc0064019803e137c07a847902fa002c1db90d3058a0cd4077906e8027007c07a8025001601c40be81811fba11b4aab92ab09ae43a48738213076e))) (q (ReplayFast.packedGroup 2 0x2bc080802a800f00140038001001602e4aab8009002a0602004c001047e000c00e95f700a5001e000800300bd000601480010b5a001c004800100f6001405a801702ba24a4006844b1f320cb437e400d8b560002003c001000e16ac00b8005000202d40ae800900f600fc0068385065a013402a8db7144a) (q (ReplayFast.packedGroup 1 0x2c0578005153e001c2258003008e02c2002c0010016001c2258003015e001400b83b7059615f400481a70b5e028a004c0070896000411f80030016) (ReplayFast.packedGroup 0 0x7b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37387 : (runProg 6 (evenMask 217) (s37387,get4 s37387 0) p37387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h95 h100 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37387 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R Z7298 u95 95),(R u1 Z5 1)⟩,⟨Z705,(R Z4981 u106 106),Z705,Z705⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5461,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u110 Z2495 110),(R Z5781 u106 106),(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨(R u84 Z184 84),Z4396,Z7540,(R u84 Z184 84)⟩,⟨Z864,(R Z5196 u100 100),Z864,Z864⟩,⟨Z1833,(R Z5545 u106 106),Z1833,Z1833⟩,⟨Z2761,Z5846,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z363 71),Z4688,(R (R Z7762 u28 28) u92 92),(R u71 Z363 71)⟩,⟨Z1077,Z5298,Z1077,Z1077⟩,⟨Z2024,Z5632,Z2024,Z2024⟩,⟨(R u121 Z2961 121),Z6860,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R (R Z4850 u43 43) u107 107),Z548,Z548⟩,⟨(R u121 Z1268 121),(R (R Z5389 u43 43) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),(R Z5707 u100 100),(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3413,Z7079,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3854,(R (R Z7358 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R Z5001 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R (R Z5477 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R (R Z5797 u43 43) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,(R Z4487 u100 100),(R Z7597 u95 95),Z270⟩,⟨(R u84 Z905 84),Z5222,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1911,Z5564,Z1911,Z1911⟩,⟨Z2838,Z5862,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z415 65),Z4747,(R Z7784 u95 95),(R u65 Z415 65)⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨Z2058,(R Z5659 u100 100),Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R (R Z6922 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z585,(R (R Z4871 u43 43) u107 107),Z585,Z585⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5406,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2339,(R (R Z5724 u43 43) u107 107),Z2339,Z2339⟩,⟨Z3449,(R (R Z7133 u28 28) u92 92),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R (R Z7448 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z785,(R (R Z5021 u43 43) u107 107),Z785,Z785⟩,⟨Z1734,Z5495,Z1734,Z1734⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z5813 u43 43) u107 107),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4570 u106 106),(R (R (R Z7688 u28 28) u92 92) u95 95),(R u7 Z305 7)⟩,⟨(R u84 Z997 84),(R Z5257 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1951,(R (R Z5588 u100 100) u106 106),Z1951,Z1951⟩,⟨Z2863,Z6744,Z2863,Z2863⟩⟩,⟨⟨Z456,Z4798,Z7829,Z456⟩,⟨Z1182,(R Z5356 u100 100),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R (R (R Z5675 u43 43) u100 100) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6976,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z624,Z4901,Z624,Z624⟩,⟨(R Z1393 u95 95),Z5425,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2417,Z5746,Z2417,Z2417⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4245,Z7487,(R u7 (R u1 Z89 1) 7)⟩,⟨Z807,Z5040,Z807,Z807⟩,⟨Z1788,Z5516,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5830,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4614 u43 43) u107 107),(R (R Z7742 u28 28) u92 92),(R u71 Z331 71)⟩,⟨Z1046,(R (R Z5279 u43 43) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R Z5613 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R Z6840 u28 28) u92 92),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z491 u106 106),Z4832,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u84 Z1220 84),(R (R (R Z5373 u43 43) u106 106) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2256,(R Z5691 u100 100),Z2256,Z2256⟩,⟨Z3355,Z7009,Z3355,Z3355⟩⟩,⟨⟨Z663,Z4947,Z663,Z663⟩,⟨Z1559,(R (R (R Z5445 u43 43) u100 100) u107 107),Z1559,Z1559⟩,⟨Z2459,(R Z5764 u106 106),Z2459,Z2459⟩,⟨Z3635,(R (R Z7251 u28 28) u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,Z7314,(R u1 Z12 1)⟩,⟨(R u7 Z714 7),Z4987,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5465 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z5785 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4416,(R (R Z7568 u28 28) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨Z882,Z5206,Z882,Z882⟩,⟨Z1874,(R Z5549 u106 106),Z1874,Z1874⟩,⟨(R (R Z2770 u118 118) u125 125),Z5850,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4724,(R Z7769 u95 95),(R u71 Z367 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5302,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2036,Z5640,Z2036,Z2036⟩,⟨Z3018,Z6874,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4857,Z555,Z555⟩,⟨(R u121 Z1276 121),Z5393,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,(R Z5712 u106 106),Z2306,Z2306⟩,⟨Z3420,Z7112,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3931,Z7383,(R u65 Z29 65)⟩,⟨Z768,Z5008,Z768,Z768⟩,⟨Z1713,Z5481,Z1713,Z1713⟩,⟨Z2560,(R (R Z5801 u43 43) u107 107),Z2560,Z2560⟩⟩,⟨⟨Z289,(R Z4505 u100 100),(R (R Z7644 u28 28) u92 92),Z289⟩,⟨Z910,(R Z5237 u106 106),Z910,Z910⟩,⟨Z1921,Z5572,Z1921,Z1921⟩,⟨Z2843,Z5866,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z424 65),Z4768,(R Z7791 u95 95),(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),Z5332,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R (R (R (R Z5663 u43 43) u100 100) u106 106) u107 107),Z2072,Z2072⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z6936 u28 28) u92 92),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4875 u43 43) u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1341,Z5410,Z1341,Z1341⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5732,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3472,(R Z7139 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4082 u106 106),(R Z7455 u95 95),(R u1 Z45 1)⟩,⟨Z794,(R (R Z5025 u43 43) u107 107),Z794,Z794⟩,⟨Z1757,Z5500,Z1757,Z1757⟩,⟨(R u116 Z2645 116),Z5817,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4583 u106 106),(R (R Z7692 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5264,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1957,(R Z5593 u100 100),Z1957,Z1957⟩,⟨Z2868,Z6773,Z2868,Z2868⟩⟩,⟨⟨Z461,(R Z4803 u106 106),Z7847,Z461⟩,⟨Z1197,(R Z5360 u100 100),Z1197,Z1197⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R (R Z5679 u43 43) u100 100) u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3263 u95 95) u125 125),(R (R Z6993 u28 28) u92 92),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5431 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2427 u43 43),Z5752,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3545,(R (R Z7178 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4279 u43 43) u107 107),(R (R Z7512 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z5044,Z811,Z811⟩,⟨(R Z1814 u100 100),(R (R (R Z5523 u43 43) u100 100) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z5834,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R (R Z7747 u28 28) u92 92),(R u7 Z335 7)⟩,⟨Z1053,(R (R Z5284 u43 43) u107 107),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R Z5618 u43 43) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2923 116),(R (R Z6844 u28 28) u92 92),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z515 u43 43),Z4837,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1224,(R Z5377 u106 106),Z1224,Z1224⟩,⟨Z2260,(R Z5695 u100 100),Z2260,Z2260⟩,⟨Z3373,(R (R Z7043 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4951,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1566,(R Z5449 u100 100),Z1566,Z1566⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z5768 u106 106),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3642,(R (R Z7256 u28 28) u92 92),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3752,Z7337,(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R (R (R Z4993 u43 43) u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1680 u161 161),(R Z5469 u106 106),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u57 Z2521 57),(R (R Z5789 u43 43) u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4470 u100 100),(R (R (R Z7588 u28 28) u92 92) u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z891 84),Z5211,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,(R (R Z5553 u43 43) u107 107),Z1893,Z1893⟩,⟨Z2827,Z5854,Z2827,Z2827⟩⟩,⟨⟨Z386,Z4736,(R Z7773 u95 95),Z386⟩,⟨Z1103,Z5312,Z1103,Z1103⟩,⟨Z2044,Z5646,Z2044,Z2044⟩,⟨(R u57 Z3029 57),(R Z6892 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z564,(R Z4863 u106 106),Z564,Z564⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z5716 u106 106),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3427,Z7123,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3976,Z7428,(R u65 Z33 65)⟩,⟨Z773,(R Z5013 u106 106),Z773,Z773⟩,⟨Z1720,Z5485,Z1720,Z1720⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5805 u43 43) u107 107),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z294,Z4524,(R (R Z7648 u28 28) u92 92),Z294⟩,⟨(R Z938 u20 20),(R (R Z5248 u100 100) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5576,Z1925,Z1925⟩,⟨Z2853,Z5870,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z431 65),Z4782,Z7799,(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),Z5338,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),(R (R Z5667 u100 100) u106 106),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6942,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨(R (R Z1363 u28 28) u155 155),Z5414,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u110 (R Z2396 u106 106) 110),Z5737,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4113,Z7463,(R u65 Z65 65)⟩,⟨Z798,Z5030,Z798,Z798⟩,⟨(R (R Z1762 u100 100) u106 106),Z5505,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2657,Z5821,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4592 u43 43) u107 107),(R (R (R Z7733 u28 28) u92 92) u95 95),(R u71 Z322 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5271 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u110 Z1965 110),(R Z5598 u106 106),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2875,(R (R Z6796 u28 28) u92 92),Z2875,Z2875⟩⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨Z1206,(R (R Z5364 u43 43) u107 107),Z1206,Z1206⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5683 u100 100),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3322,(R (R Z6997 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5436,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2443,(R (R (R Z5756 u43 43) u106 106) u107 107),Z2443,Z2443⟩,⟨Z3550,Z7209,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,(R Z4323 u100 100),(R (R Z7526 u28 28) u92 92),Z141⟩,⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5529 u100 100),Z1819,Z1819⟩,⟨Z2735,Z5838,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),Z4643,(R (R Z7751 u28 28) u92 92),(R u7 Z339 7)⟩,⟨Z1064,Z5288,Z1064,Z1064⟩,⟨(R u71 Z2012 71),(R (R Z5622 u43 43) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R Z6849 u95 95),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z525,(R Z4841 u100 100),Z525,Z525⟩,⟨Z1232,(R Z5381 u106 106),Z1232,Z1232⟩,⟨(R Z2265 u43 43),(R Z5699 u100 100),(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3380,(R (R Z7058 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z683,(R (R Z4957 u43 43) u107 107),Z683,Z683⟩,⟨Z1579,(R Z5453 u100 100),Z1579,Z1579⟩,⟨(R u110 Z2481 110),(R Z5773 u106 106),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3649,Z7272,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R (R (R Z7353 u28 28) u92 92) u95 95),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4997 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R Z5473 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R (R Z5793 u43 43) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z265,(R (R Z4476 u100 100) u106 106),(R (R Z7592 u28 28) u92 92),Z265⟩,⟨(R u84 Z901 84),Z5216,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,(R (R Z5558 u43 43) u107 107),Z1902,Z1902⟩,⟨Z2832,Z5858,Z2832,Z2832⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4742 u43 43) u107 107),(R Z7779 u95 95),(R u1 Z396 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5318 u43 43) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2052,(R (R Z5653 u100 100) u106 106),Z2052,Z2052⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z577,(R Z4867 u106 106),Z577,Z577⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5402,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u110 Z2325 110),(R (R Z5720 u43 43) u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3443,(R (R Z7129 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4016 u43 43) u107 107),(R (R (R Z7444 u28 28) u92 92) u95 95),(R u1 Z37 1)⟩,⟨Z779,(R Z5017 u106 106),Z779,Z779⟩,⟨Z1726,Z5490,Z1726,Z1726⟩,⟨Z2613,(R (R Z5809 u43 43) u107 107),Z2613,Z2613⟩⟩,⟨⟨Z298,Z4545,(R Z7656 u95 95),Z298⟩,⟨(R u84 Z945 84),(R Z5252 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5583,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2858,Z6725,Z2858,Z2858⟩⟩,⟨⟨Z446,Z4793,Z7812,Z446⟩,⟨(R u71 Z1165 71),(R Z5352 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R (R Z5671 u100 100) u106 106),Z2083,Z2083⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z6961 u28 28) u92 92),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z618,Z4888,Z618,Z618⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5419 u100 100),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2405,Z5741,Z2405,Z2405⟩,⟨Z3503,Z7158,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4224,Z7475,(R u65 Z69 65)⟩,⟨Z803,Z5036,Z803,Z803⟩,⟨Z1768,(R Z5511 u106 106),Z1768,Z1768⟩,⟨(R u116 Z2694 116),Z5825,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4603 u43 43) u107 107),(R (R (R Z7737 u28 28) u92 92) u95 95),(R u71 Z327 71)⟩,⟨Z1024,(R Z5275 u106 106),Z1024,Z1024⟩,⟨(R u7 Z1981 7),Z5606,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R (R Z6819 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z487,Z4824,Z487,Z487⟩,⟨Z1212,Z5369,Z1212,Z1212⟩,⟨Z2242,(R Z5687 u100 100),Z2242,Z2242⟩,⟨Z3328,(R Z7003 u95 95),Z3328,Z3328⟩⟩,⟨⟨Z652,Z4941,Z652,Z652⟩,⟨(R (R Z1499 u95 95) u125 125),Z5441,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2451,(R (R (R Z5760 u43 43) u106 106) u107 107),Z2451,Z2451⟩,⟨Z3611,Z7242,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4368,(R Z7533 u95 95),(R Z165 u20 20)⟩,⟨(R u65 Z853 65),Z5052,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z5842,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R (R Z7756 u28 28) u92 92),(R u7 Z343 7)⟩,⟨Z1073,Z5293,Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z5626,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6855 u95 95),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4846 u100 100),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5385 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2287,(R Z5703 u100 100),Z2287,Z2287⟩,⟨Z3386,(R Z7073 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u110 Z691 110),Z4964,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5457,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2487,(R Z5777 u106 106),Z2487,Z2487⟩,⟨Z3665,Z7280,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,Z7300,(R u1 Z6 1)⟩,⟨(R u7 Z707 7),Z4983,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5462,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2498,(R Z5782 u106 106),Z2498,Z2498⟩⟩,⟨⟨(R Z189 u100 100),Z4408,Z7546,(R Z189 u100 100)⟩,⟨Z869,(R Z5198 u106 106),Z869,Z869⟩,⟨Z1836,(R Z5546 u106 106),Z1836,Z1836⟩,⟨(R (R Z2766 u118 118) u125 125),Z5847,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4704,(R (R Z7763 u28 28) u92 92),(R u71 Z364 71)⟩,⟨Z1079,Z5299,Z1079,Z1079⟩,⟨Z2030,Z5634,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6864,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z550,Z4852,Z550,Z550⟩,⟨(R u121 Z1270 121),Z5390,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R (R Z5708 u43 43) u106 106) u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3415,(R (R Z7085 u28 28) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R (R Z7359 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R Z754 u95 95),(R Z5002 u106 106),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1704 65),(R (R Z5478 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2550 121),(R (R Z5798 u43 43) u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z272,(R Z4490 u100 100),(R (R Z7633 u28 28) u92 92),Z272⟩,⟨(R u84 Z906 84),(R Z5223 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1914,Z5566,Z1914,Z1914⟩,⟨Z2839,Z5863,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z418 65),Z4748,(R Z7787 u95 95),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5326,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2059,(R Z5660 u100 100),Z2059,Z2059⟩,⟨(R Z3069 u107 107),(R Z6923 u95 95),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z587,(R (R Z4872 u43 43) u107 107),Z587,Z587⟩,⟨(R (R Z1338 u92 92) u122 122),Z5407,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2347 u125 125),Z5728,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3469,(R (R Z7134 u28 28) u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R (R Z7449 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z787,(R (R Z5022 u43 43) u107 107),Z787,Z787⟩,⟨Z1735,Z5496,Z1735,Z1735⟩,⟨(R u116 Z2640 116),(R (R Z5814 u43 43) u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4573 u106 106),(R (R Z7689 u28 28) u92 92),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),(R Z5258 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u110 Z1952 110),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2864,(R (R Z6754 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z457,Z4799,Z7834,Z457⟩,⟨Z1184,(R Z5357 u100 100),Z1184,Z1184⟩,⟨(R u57 Z2102 57),(R (R (R Z5676 u43 43) u100 100) u107 107),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z6978,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4903,Z625,Z625⟩,⟨Z1447,Z5426,Z1447,Z1447⟩,⟨(R Z2423 u43 43),Z5748,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,Z7166,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R (R Z7491 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,Z5041,Z808,Z808⟩,⟨(R Z1790 u43 43),Z5519,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2703 116),Z5831,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4616 u43 43) u107 107),(R (R Z7743 u28 28) u92 92),(R u71 Z332 71)⟩,⟨Z1047,(R (R Z5280 u43 43) u107 107),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R Z5615 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2910 116),(R (R Z6841 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z492 u106 106),Z4834,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u84 Z1221 84),(R Z5374 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2257,(R Z5692 u100 100),Z2257,Z2257⟩,⟨Z3357,Z7010,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4948,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z5446 u100 100),Z1560,Z1560⟩,⟨Z2461,(R Z5765 u106 106),Z2461,Z2461⟩,⟨Z3637,(R (R Z7252 u28 28) u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R (R Z7322 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),Z4989,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5466 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z5786 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4420,Z7572,(R u7 (R u1 Z207 1) 7)⟩,⟨Z884,Z5208,Z884,Z884⟩,⟨Z1876,(R Z5550 u106 106),Z1876,Z1876⟩,⟨(R Z2771 u125 125),Z5851,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4729,(R Z7770 u95 95),(R u71 Z368 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5305,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2038,Z5641,Z2038,Z2038⟩,⟨(R u57 Z3019 57),Z6875,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,(R (R (R Z4859 u43 43) u106 106) u107 107),Z557,Z557⟩,⟨(R u121 Z1277 121),Z5394,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z5713 u106 106),Z2310,Z2310⟩,⟨Z3422,(R (R Z7118 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3939 u43 43) u107 107),Z7407,(R u65 Z30 65)⟩,⟨Z770,Z5010,Z770,Z770⟩,⟨Z1715,Z5482,Z1715,Z1715⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z5802 u43 43) u107 107),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,(R Z4507 u100 100),(R (R Z7645 u28 28) u92 92),Z290⟩,⟨Z915,Z5245,Z915,Z915⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨Z2848,Z5867,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u100 100),(R Z7793 u95 95),(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),Z5333,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2076,(R (R Z5664 u100 100) u106 106),Z2076,Z2076⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6937 u95 95),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z596 u92 92),Z4876,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5733,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3475,(R Z7141 u95 95),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4087 u43 43) u107 107),(R Z7456 u95 95),(R u65 Z62 65)⟩,⟨Z795,(R (R Z5026 u43 43) u107 107),Z795,Z795⟩,⟨(R (R Z1759 u100 100) u106 106),Z5501,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u116 Z2647 116),Z5818,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4584 u106 106),(R (R Z7693 u28 28) u92 92),(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5266,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u110 Z1959 110),(R Z5595 u100 100),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2872,Z6774,Z2872,Z2872⟩⟩,⟨⟨Z462,(R (R Z4804 u43 43) u107 107),Z462,Z462⟩,⟨Z1202,(R Z5361 u100 100),Z1202,Z1202⟩,⟨Z2140,(R Z5680 u100 100),Z2140,Z2140⟩,⟨Z3317,(R (R Z6994 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z637,(R Z4927 u106 106),Z637,Z637⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5433 u106 106),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2435,(R (R (R Z5753 u43 43) u106 106) u107 107),Z2435,Z2435⟩,⟨Z3546,Z7181,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4308,Z7518,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z5045,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5524 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z5835,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4636,(R (R Z7748 u28 28) u92 92),(R u7 Z336 7)⟩,⟨Z1056,Z5285,Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R (R Z5619 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6845 u28 28) u92 92),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4838 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1225 84),(R Z5378 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2261,(R Z5696 u100 100),Z2261,Z2261⟩,⟨Z3375,(R Z7044 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z679,(R Z4954 u100 100),Z679,Z679⟩,⟨Z1574,(R Z5450 u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5769 u106 106),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3644,(R Z7259 u95 95),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3753,(R (R Z7343 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4994 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5470 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2524 57),(R (R Z5790 u43 43) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4473 u100 100) u106 106),(R (R Z7589 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5213 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,(R (R Z5555 u43 43) u107 107),Z1894,Z1894⟩,⟨Z2829,Z5855,Z2829,Z2829⟩⟩,⟨⟨Z387,Z4738,(R Z7775 u95 95),Z387⟩,⟨Z1105,(R Z5315 u100 100),Z1105,Z1105⟩,⟨Z2047,Z5647,Z2047,Z2047⟩,⟨(R u57 Z3031 57),Z6893,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z573,(R Z4864 u106 106),Z573,Z573⟩,⟨Z1296,Z5399,Z1296,Z1296⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z5717 u43 43) u107 107),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3428,Z7124,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,Z7430,(R u65 Z34 65)⟩,⟨Z774,(R Z5014 u106 106),Z774,Z774⟩,⟨Z1723,Z5486,Z1723,Z1723⟩,⟨(R u116 Z2589 116),(R (R Z5806 u43 43) u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z295,Z4530,(R Z7652 u95 95),Z295⟩,⟨(R Z940 u20 20),(R (R (R Z5249 u43 43) u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5579,Z1928,Z1928⟩,⟨Z2854,Z5871,Z2854,Z2854⟩⟩,⟨⟨Z436,Z4784,Z7800,Z436⟩,⟨(R u7 Z1148 7),(R Z5342 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,(R (R Z5668 u100 100) u106 106),Z2080,Z2080⟩,⟨Z3211,Z6943,Z3211,Z3211⟩⟩,⟨⟨Z602,Z4885,Z602,Z602⟩,⟨(R (R Z1364 u28 28) u155 155),Z5415,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2401,Z5738,Z2401,Z2401⟩,⟨Z3498,Z7149,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,Z7464,(R u65 Z66 65)⟩,⟨Z800,Z5032,Z800,Z800⟩,⟨(R Z1763 u106 106),Z5506,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z5822,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4594 u43 43) u107 107),(R (R (R Z7734 u28 28) u92 92) u95 95),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5272 u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u110 Z1968 110),(R (R Z5599 u43 43) u107 107),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2876,Z6802,Z2876,Z2876⟩⟩,⟨⟨Z478,Z4813,Z478,Z478⟩,⟨(R Z1207 u20 20),Z5366,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5684 u100 100),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3323,(R (R Z6998 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z649,Z4937,Z649,Z649⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5437,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2448 u107 107),(R (R (R Z5757 u43 43) u106 106) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3608,(R (R Z7217 u28 28) u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4336 u43 43) u107 107),(R (R Z7527 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5530 u100 100),Z1820,Z1820⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z5839,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z340 7),Z4644,(R (R Z7753 u28 28) u92 92),(R u7 Z340 7)⟩,⟨Z1067,Z5290,Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R (R Z5623 u43 43) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2945 57),(R Z6851 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z540,(R Z4842 u100 100),Z540,Z540⟩,⟨Z1235,(R (R Z5382 u43 43) u107 107),Z1235,Z1235⟩,⟨(R Z2266 u43 43),(R Z5700 u100 100),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,(R Z7059 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u110 Z685 110),Z4958,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1606,(R Z5454 u106 106),Z1606,Z1606⟩,⟨(R u110 Z2482 110),(R Z5774 u106 106),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3651,Z7275,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R (R Z7355 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z4998 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R (R Z5474 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),(R (R Z5794 u43 43) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R Z7593 u28 28) u92 92),Z267⟩,⟨(R u84 Z902 84),Z5218,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1903,Z5560,Z1903,Z1903⟩,⟨Z2833,Z5859,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z398 1),Z4743,(R Z7781 u95 95),(R u1 Z398 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5319,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2053,(R (R (R Z5654 u43 43) u100 100) u107 107),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R (R Z6907 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z579,(R (R Z4868 u43 43) u107 107),Z579,Z579⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5403,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2330 110),(R (R Z5721 u43 43) u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3445,(R (R Z7130 u28 28) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R (R Z7445 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z780,(R Z5018 u106 106),Z780,Z780⟩,⟨Z1729,Z5491,Z1729,Z1729⟩,⟨Z2626,(R (R Z5810 u43 43) u107 107),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z302 7),Z4548,(R Z7659 u95 95),(R u7 Z302 7)⟩,⟨(R u84 Z948 84),(R Z5253 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5584,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2859,(R (R Z6738 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z450,Z4794,Z7823,Z450⟩,⟨(R u71 Z1167 71),(R (R Z5353 u100 100) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R (R Z5672 u43 43) u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6964,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z620,Z4892,Z620,Z620⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5421 u106 106),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2409,Z5742,Z2409,Z2409⟩,⟨Z3505,Z7160,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4228,Z7476,(R u65 Z70 65)⟩,⟨Z804,Z5037,Z804,Z804⟩,⟨Z1771,(R (R Z5512 u43 43) u107 107),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5826,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4604 u43 43) u107 107),(R (R (R Z7738 u28 28) u92 92) u95 95),(R u71 Z328 71)⟩,⟨Z1030,(R Z5276 u106 106),Z1030,Z1030⟩,⟨(R u7 Z1984 7),(R (R (R Z5608 u43 43) u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z6823,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z488 u106 106),Z4825,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u84 Z1213 84),Z5370,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2253,(R Z5688 u100 100),Z2253,Z2253⟩,⟨Z3351,(R Z7004 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z653,(R Z4942 u106 106),Z653,Z653⟩,⟨Z1554,Z5442,Z1554,Z1554⟩,⟨(R Z2452 u107 107),(R Z5761 u106 106),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R (R (R Z7248 u28 28) u92 92) u95 95),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4376 u100 100),(R Z7534 u95 95),(R Z166 u20 20)⟩,⟨(R u65 Z854 65),Z5053,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R (R Z2745 u61 61) u181 181),Z5843,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R (R Z7758 u28 28) u92 92),(R u7 Z344 7)⟩,⟨Z1074,Z5294,Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z5628,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6856,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4847 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1245 57),(R (R Z5386 u43 43) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5704 u100 100),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3388,Z7076,Z3388,Z3388⟩⟩,⟨⟨(R u110 Z693 110),(R Z4967 u100 100),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5458,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2489,(R Z5778 u106 106),Z2489,Z2489⟩,⟨Z3670,Z7282,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,Z7301,(R u1 Z7 1)⟩,⟨(R u7 Z710 7),Z4984,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5463,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2505 u128 128),(R Z5783 u106 106),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4412,Z7548,(R u7 (R u1 Z195 1) 7)⟩,⟨Z873,Z5200,Z873,Z873⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z5547 u106 106),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R (R Z2767 u118 118) u125 125),Z5848,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R (R Z7765 u28 28) u92 92),(R u71 Z365 71)⟩,⟨Z1082,Z5300,Z1082,Z1082⟩,⟨Z2032,Z5636,Z2032,Z2032⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4853,Z551,Z551⟩,⟨(R u121 Z1271 121),Z5391,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z5709 u106 106),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3417,(R (R Z7097 u28 28) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7365 u95 95),(R u65 Z27 65)⟩,⟨Z758,Z5006,Z758,Z758⟩,⟨Z1706,(R (R Z5479 u43 43) u107 107),Z1706,Z1706⟩,⟨(R u121 Z2551 121),(R (R Z5799 u43 43) u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z285,(R Z4492 u100 100),Z7637,Z285⟩,⟨Z908,Z5233,Z908,Z908⟩,⟨Z1919,Z5569,Z1919,Z1919⟩,⟨Z2840,Z5864,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z421 65),Z4749,(R Z7788 u95 95),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5328 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,(R Z5661 u100 100),Z2070,Z2070⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z590,(R (R Z4873 u43 43) u107 107),Z590,Z590⟩,⟨(R (R Z1339 u94 94) u122 122),Z5408,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5729,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3470,(R (R Z7136 u28 28) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4058,(R (R Z7450 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z790,(R (R Z5023 u43 43) u107 107),Z790,Z790⟩,⟨Z1737,Z5497,Z1737,Z1737⟩,⟨(R u116 Z2642 116),(R (R Z5815 u43 43) u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4580 u106 106),(R (R Z7690 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5259 u43 43) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1954,(R Z5590 u100 100),Z1954,Z1954⟩,⟨Z2865,(R Z6755 u95 95),Z2865,Z2865⟩⟩,⟨⟨Z459,Z4800,Z7841,Z459⟩,⟨Z1191,(R Z5358 u100 100),Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R (R (R Z5677 u43 43) u100 100) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z6982 u28 28) u92 92),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4921,Z628,Z628⟩,⟨Z1461,Z5428,Z1461,Z1461⟩,⟨Z2425,Z5749,Z2425,Z2425⟩,⟨Z3522,Z7167,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4272,(R (R Z7502 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨Z809,Z5042,Z809,Z809⟩,⟨(R Z1791 u43 43),(R Z5521 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5832,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4620 u43 43) u107 107),(R (R Z7744 u28 28) u92 92),(R u71 Z333 71)⟩,⟨Z1049,(R (R Z5281 u43 43) u107 107),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z5616 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2911 116),(R (R Z6842 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z4835,Z493,Z493⟩,⟨Z1222,(R Z5375 u106 106),Z1222,Z1222⟩,⟨Z2258,(R Z5693 u100 100),Z2258,Z2258⟩,⟨Z3359,Z7011,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4949,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1562,(R Z5447 u100 100),Z1562,Z1562⟩,⟨Z2463,(R Z5766 u106 106),Z2463,Z2463⟩,⟨Z3639,(R (R Z7253 u28 28) u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,Z7326,(R u1 Z14 1)⟩,⟨(R u7 Z719 7),Z4990,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5467 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z5787 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4464,(R (R Z7578 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z885 u20 20),Z5209,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R (R Z5551 u43 43) u107 107),Z1879,Z1879⟩,⟨Z2825,Z5852,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4732,(R Z7771 u95 95),(R u71 Z369 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5309,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2041,Z5642,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6878,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,(R Z4860 u106 106),Z559,Z559⟩,⟨(R u121 Z1279 121),Z5395,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R Z5714 u106 106),Z2313,Z2313⟩,⟨Z3424,Z7120,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3947,(R (R Z7413 u28 28) u92 92),(R u65 Z31 65)⟩,⟨Z771,Z5011,Z771,Z771⟩,⟨Z1717,Z5483,Z1717,Z1717⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z5803 u43 43) u107 107),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,(R Z4508 u100 100),(R (R Z7646 u28 28) u92 92),Z292⟩,⟨Z917,Z5246,Z917,Z917⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨Z2850,Z5868,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),(R Z4774 u106 106),(R Z7795 u95 95),(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5334,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),(R (R Z5665 u100 100) u106 106),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6939,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z597 u92 92),Z4877,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1359,Z5412,Z1359,Z1359⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5734,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3488,Z7146,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4088 u43 43) u107 107),(R Z7457 u95 95),(R u65 Z63 65)⟩,⟨Z796,(R (R Z5027 u43 43) u107 107),Z796,Z796⟩,⟨(R (R Z1760 u100 100) u106 106),Z5502,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2649 116),Z5819,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4590 u43 43) u107 107),(R (R Z7696 u28 28) u92 92),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R (R Z5268 u43 43) u106 106) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u110 Z1961 110),(R Z5596 u100 100),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2873,(R (R Z6783 u28 28) u92 92),Z2873,Z2873⟩⟩,⟨⟨Z464,Z4808,Z464,Z464⟩,⟨(R Z1203 u20 20),(R Z5362 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,(R Z5681 u100 100),Z2145,Z2145⟩,⟨Z3319,(R (R Z6995 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z641,Z4931,Z641,Z641⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5434 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2437,(R (R (R Z5754 u43 43) u106 106) u107 107),Z2437,Z2437⟩,⟨Z3547,(R (R Z7192 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4320,(R (R Z7523 u28 28) u92 92),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),Z5046,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5526 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2719,Z5836,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4640,(R (R Z7749 u28 28) u92 92),(R u7 Z337 7)⟩,⟨Z1058,Z5286,Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R (R Z5620 u43 43) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),(R (R Z6847 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4839 u100 100) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1226 84),(R Z5379 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,(R Z5697 u100 100),Z2262,Z2262⟩,⟨Z3376,Z7047,Z3376,Z3376⟩⟩,⟨⟨Z680,Z4955,Z680,Z680⟩,⟨Z1577,(R Z5451 u100 100),Z1577,Z1577⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5770 u106 106),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3645,(R Z7261 u95 95),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7347,(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4995 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5471 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2525 57),(R (R Z5791 u43 43) u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z247,(R (R Z4474 u100 100) u106 106),(R (R Z7590 u28 28) u92 92),Z247⟩,⟨(R u84 Z894 84),Z5214,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1897,(R (R Z5556 u43 43) u107 107),Z1897,Z1897⟩,⟨Z2830,Z5856,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z389 1),(R Z4739 u100 100),(R Z7777 u95 95),(R u1 Z389 1)⟩,⟨Z1114,Z5316,Z1114,Z1114⟩,⟨Z2048,Z5650,Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z574,(R Z4865 u106 106),Z574,Z574⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5400,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5718 u43 43) u107 107),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3430,Z7127,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3996,(R (R Z7434 u28 28) u92 92),Z35⟩,⟨Z777,(R Z5015 u106 106),Z777,Z777⟩,⟨Z1724,Z5487,Z1724,Z1724⟩,⟨(R u116 Z2602 116),(R (R Z5807 u43 43) u107 107),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z296,Z4542,(R Z7654 u95 95),Z296⟩,⟨(R Z942 u20 20),(R Z5250 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z5580,Z1931,Z1931⟩,⟨Z2855,Z5872,Z2855,Z2855⟩⟩,⟨⟨Z440,(R Z4787 u100 100),Z7808,Z440⟩,⟨(R u7 Z1149 7),Z5344,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),(R (R Z5669 u100 100) u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3228,(R (R Z6949 u28 28) u92 92),Z3228,Z3228⟩⟩,⟨⟨Z609,Z4886,Z609,Z609⟩,⟨Z1381,Z5416,Z1381,Z1381⟩,⟨Z2403,Z5739,Z2403,Z2403⟩,⟨Z3500,Z7151,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4212,Z7465,(R u65 Z67 65)⟩,⟨Z801,Z5033,Z801,Z801⟩,⟨(R (R Z1764 u100 100) u106 106),Z5508,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2665,Z5823,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4596 u43 43) u107 107),(R (R (R Z7735 u28 28) u92 92) u95 95),(R u71 Z325 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5273 u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1973 u118 118),Z5602,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2877,(R (R Z6808 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z480,(R Z4814 u100 100),Z480,Z480⟩,⟨(R u84 Z1209 84),Z5367,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5685 u100 100),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3325,(R (R Z7000 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z650,Z4939,Z650,Z650⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5438,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R Z2449 u107 107),(R (R (R Z5758 u43 43) u106 106) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,Z7220,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z4342,(R (R Z7530 u28 28) u92 92),Z163⟩,⟨(R u65 Z849 65),Z5050,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5531 u100 100),Z1822,Z1822⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z5840,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z341 7),Z4661,(R (R Z7754 u28 28) u92 92),(R u7 Z341 7)⟩,⟨Z1070,Z5291,Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5624 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z6852 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4843 u100 100),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1239 57),(R (R Z5383 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2267 u43 43),(R Z5701 u100 100),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,Z7062,Z3384,Z3384⟩⟩,⟨⟨(R u110 Z687 110),Z4960,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1614,(R (R Z5455 u43 43) u107 107),Z1614,Z1614⟩,⟨(R u110 Z2484 110),(R Z5775 u106 106),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3661,Z7278,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R (R Z7356 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z4999 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R (R Z5475 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R (R Z5795 u43 43) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,(R (R (R Z4480 u43 43) u100 100) u107 107),(R (R Z7594 u28 28) u92 92),Z268⟩,⟨(R u84 Z903 84),Z5220,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1905,Z5562,Z1905,Z1905⟩,⟨Z2834,Z5860,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z402 1),Z4745,(R Z7782 u95 95),(R u1 Z402 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5320,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2054,(R Z5656 u100 100),Z2054,Z2054⟩,⟨(R u121 Z3055 121),Z6911,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z581,(R (R Z4869 u43 43) u107 107),Z581,Z581⟩,⟨Z1322,Z5404,Z1322,Z1322⟩,⟨Z2334,(R (R Z5722 u43 43) u107 107),Z2334,Z2334⟩,⟨Z3446,(R (R Z7131 u28 28) u92 92),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R (R Z7446 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z782,(R Z5019 u106 106),Z782,Z782⟩,⟨Z1730,Z5492,Z1730,Z1730⟩,⟨Z2630,(R (R Z5811 u43 43) u107 107),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4555 u43 43) u106 106) u107 107),Z7663,(R u7 Z303 7)⟩,⟨(R u84 Z952 84),(R Z5254 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5586,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2860,(R Z6739 u95 95),Z2860,Z2860⟩⟩,⟨⟨Z452,Z4796,Z7824,Z452⟩,⟨(R u71 Z1171 71),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5673 u43 43) u100 100) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6965,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z621,Z4896,Z621,Z621⟩,⟨(R Z1391 u92 92),(R (R Z5422 u43 43) u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2411,Z5743,Z2411,Z2411⟩,⟨Z3506,Z7162,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,Z7479,(R u65 Z71 65)⟩,⟨Z805,Z5038,Z805,Z805⟩,⟨Z1777,Z5514,Z1777,Z1777⟩,⟨(R u116 Z2697 116),Z5827,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4608 u43 43) u107 107),(R (R (R Z7740 u28 28) u92 92) u95 95),(R u71 Z329 71)⟩,⟨Z1032,(R (R Z5277 u43 43) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R Z5610 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z6829 u28 28) u92 92),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4828 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1215 84),Z5371,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,(R Z5689 u100 100),Z2254,Z2254⟩,⟨Z3352,(R Z7005 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z654,Z4944,Z654,Z654⟩,⟨Z1555,(R Z5443 u100 100),Z1555,Z1555⟩,⟨(R Z2453 u107 107),(R Z5762 u106 106),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3632,(R (R Z7249 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4388 u43 43) u107 107),(R Z7535 u95 95),(R u84 Z179 84)⟩,⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R (R (R Z5542 u43 43) u106 106) u107 107),Z1829,Z1829⟩,⟨Z2757,Z5844,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R (R Z7759 u28 28) u92 92),(R u71 Z361 71)⟩,⟨Z1075,Z5295,Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z5629,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6858,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z546,(R Z4848 u100 100),Z546,Z546⟩,⟨(R u57 Z1248 57),(R (R Z5387 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5705 u100 100),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3390,Z7077,Z3390,Z3390⟩⟩,⟨⟨(R u110 Z696 110),Z4977,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5459,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2491 110),(R Z5779 u106 106),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3690,Z7283,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R (R Z7310 u28 28) u92 92),(R u1 Z9 1)⟩,⟨(R u7 Z713 7),Z4985,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5464 u43 43) u106 106) u107 107),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2507,(R Z5784 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4413,Z7557,(R u7 (R u1 Z205 1) 7)⟩,⟨Z881,Z5204,Z881,Z881⟩,⟨Z1871,(R Z5548 u106 106),Z1871,Z1871⟩,⟨(R (R Z2769 u118 118) u125 125),Z5849,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4722,(R (R Z7767 u28 28) u92 92),(R u71 Z366 71)⟩,⟨Z1088,Z5301,Z1088,Z1088⟩,⟨Z2033,Z5637,Z2033,Z2033⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6866,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z553,Z4856,Z553,Z553⟩,⟨(R u121 Z1274 121),Z5392,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,(R Z5710 u106 106),Z2295,Z2295⟩,⟨Z3418,Z7101,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,Z7377,(R u65 Z28 65)⟩,⟨Z761,Z5007,Z761,Z761⟩,⟨Z1712,(R (R Z5480 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2556,(R (R Z5800 u43 43) u107 107),Z2556,Z2556⟩⟩,⟨⟨Z287,(R Z4494 u100 100),Z7639,Z287⟩,⟨Z909,Z5234,Z909,Z909⟩,⟨Z1920,Z5570,Z1920,Z1920⟩,⟨Z2842,Z5865,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),Z4750,(R Z7790 u95 95),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5330 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,(R Z5662 u100 100),Z2071,Z2071⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6926,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4874 u43 43) u107 107),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5409,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5730,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3471,(R Z7137 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u100 100),(R Z7453 u95 95),(R u1 Z44 1)⟩,⟨Z791,(R (R Z5024 u43 43) u107 107),Z791,Z791⟩,⟨Z1744,Z5498,Z1744,Z1744⟩,⟨(R u116 Z2644 116),(R (R Z5816 u43 43) u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4581 u106 106),(R (R Z7691 u28 28) u92 92),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),Z5262,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u110 Z1955 110),(R Z5592 u100 100),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2866,(R (R Z6769 u28 28) u92 92),Z2866,Z2866⟩⟩,⟨⟨Z460,(R Z4801 u100 100),Z7843,Z460⟩,⟨Z1196,(R Z5359 u100 100),Z1196,Z1196⟩,⟨(R u121 Z2128 121),(R (R (R Z5678 u43 43) u100 100) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z6988,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z631,(R Z4925 u100 100),Z631,Z631⟩,⟨Z1464,Z5429,Z1464,Z1464⟩,⟨(R Z2426 u43 43),Z5750,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3524,Z7171,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4274 u106 106),Z7508,(R u7 (R u1 Z101 1) 7)⟩,⟨Z810,Z5043,Z810,Z810⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5522 u100 100) u106 106),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5833,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z334,Z4622,(R (R Z7745 u28 28) u92 92),Z334⟩,⟨Z1051,(R (R Z5283 u43 43) u107 107),Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R (R Z5617 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R (R Z6843 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z514,Z4836,Z514,Z514⟩,⟨Z1223,(R Z5376 u106 106),Z1223,Z1223⟩,⟨Z2259,(R Z5694 u100 100),Z2259,Z2259⟩,⟨Z3372,Z7016,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4950,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1563,(R Z5448 u100 100),Z1563,Z1563⟩,⟨Z2472,(R Z5767 u106 106),Z2472,Z2472⟩,⟨Z3641,(R (R Z7254 u28 28) u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3750,(R (R Z7333 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R (R Z4992 u100 100) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z5468 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z5788 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4468,Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z887 u20 20),(R Z5210 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5552 u43 43) u107 107),Z1885,Z1885⟩,⟨Z2826,Z5853,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),Z4734,(R Z7772 u95 95),(R u71 Z370 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5310,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2042,Z5645,Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R (R Z6891 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,(R Z4862 u106 106),Z561,Z561⟩,⟨(R u121 Z1280 121),Z5396,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z5715 u106 106),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3425,Z7121,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3973,Z7417,(R u65 Z32 65)⟩,⟨Z772,(R (R (R Z5012 u43 43) u106 106) u107 107),Z772,Z772⟩,⟨Z1718,Z5484,Z1718,Z1718⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5804 u43 43) u107 107),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,(R (R Z4520 u43 43) u107 107),(R (R Z7647 u28 28) u92 92),Z293⟩,⟨Z928,(R Z5247 u100 100),Z928,Z928⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2852,Z5869,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z430 65),Z4777,Z7798,(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),Z5336,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),(R (R Z5666 u100 100) u106 106),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u116 Z3105 116),Z6940,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z598 u92 92),Z4881,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1361,Z5413,Z1361,Z1361⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5736,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R Z7458 u95 95),(R u65 Z64 65)⟩,⟨Z797,(R (R Z5028 u43 43) u107 107),Z797,Z797⟩,⟨(R Z1761 u100 100),Z5504,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2652,Z5820,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4591 u43 43) u107 107),(R Z7699 u95 95),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5270 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1963,(R Z5597 u100 100),Z1963,Z1963⟩,⟨Z2874,Z6787,Z2874,Z2874⟩⟩,⟨⟨Z469,Z4811,Z469,Z469⟩,⟨(R Z1205 u20 20),(R Z5363 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,(R Z5682 u100 100),Z2151,Z2151⟩,⟨Z3321,(R (R Z6996 u28 28) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z646,Z4933,Z646,Z646⟩,⟨Z1490,Z5435,Z1490,Z1490⟩,⟨Z2441,(R (R (R Z5755 u43 43) u106 106) u107 107),Z2441,Z2441⟩,⟨Z3548,Z7196,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4321 u100 100),(R (R Z7524 u28 28) u92 92),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z819 1),Z5047,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1817 u107 107),(R Z5528 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2731,Z5837,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z338 7),Z4641,(R (R Z7750 u28 28) u92 92),(R u7 Z338 7)⟩,⟨Z1062,Z5287,Z1062,Z1062⟩,⟨(R u71 Z2010 71),(R (R Z5621 u43 43) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),(R Z6848 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z522,(R (R (R Z4840 u43 43) u100 100) u107 107),Z522,Z522⟩,⟨(R u84 Z1227 84),(R Z5380 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2264 u43 43),(R Z5698 u100 100),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3378,Z7049,Z3378,Z3378⟩⟩,⟨⟨(R u110 Z682 110),(R Z4956 u106 106),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1578,(R Z5452 u100 100),Z1578,Z1578⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z5772 u106 106),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3647,Z7265,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7348,(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4996 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5472 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R (R Z5792 u43 43) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z263,(R (R Z4475 u100 100) u106 106),(R (R Z7591 u28 28) u92 92),Z263⟩,⟨Z895,Z5215,Z895,Z895⟩,⟨Z1899,(R (R Z5557 u43 43) u107 107),Z1899,Z1899⟩,⟨Z2831,Z5857,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z392 1),(R Z4741 u106 106),(R Z7778 u95 95),(R u1 Z392 1)⟩,⟨(R Z1123 u94 94),(R Z5317 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2050,Z5652,Z2050,Z2050⟩,⟨(R u121 Z3045 121),Z6896,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z576,(R Z4866 u106 106),Z576,Z576⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5401,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2323 110),(R (R Z5719 u43 43) u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3441,(R (R (R Z7128 u28 28) u92 92) u95 95),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4014 u43 43) u107 107),Z7440,(R u1 Z36 1)⟩,⟨Z778,(R Z5016 u106 106),Z778,Z778⟩,⟨Z1725,Z5488,Z1725,Z1725⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5808 u43 43) u107 107),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z297,Z4544,(R Z7655 u95 95),Z297⟩,⟨Z943,(R Z5251 u100 100),Z943,Z943⟩,⟨Z1937,Z5582,Z1937,Z1937⟩,⟨Z2856,(R (R Z6721 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z441,(R (R Z4790 u43 43) u107 107),Z7809,Z441⟩,⟨(R u71 Z1158 71),Z5350,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),(R (R Z5670 u100 100) u106 106),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3231,Z6955,Z3231,Z3231⟩⟩,⟨⟨Z611,Z4887,Z611,Z611⟩,⟨(R (R Z1388 u92 92) u95 95),Z5417,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2404,Z5740,Z2404,Z2404⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4220 u43 43) u107 107),Z7468,(R u65 Z68 65)⟩,⟨Z802,Z5034,Z802,Z802⟩,⟨Z1765,(R Z5509 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2693 116),Z5824,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4600 u43 43) u107 107),(R (R (R Z7736 u28 28) u92 92) u95 95),(R u71 Z326 71)⟩,⟨Z1023,(R Z5274 u106 106),Z1023,Z1023⟩,⟨Z1977,Z5605,Z1977,Z1977⟩,⟨Z2878,Z6812,Z2878,Z2878⟩⟩,⟨⟨Z483,(R (R Z4817 u43 43) u107 107),Z483,Z483⟩,⟨Z1210,Z5368,Z1210,Z1210⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5686 u100 100),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3326,(R Z7001 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z651,(R Z4940 u100 100),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),Z5439,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R (R (R Z5759 u43 43) u106 106) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,Z7232,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4364,(R Z7531 u95 95),(R Z164 u20 20)⟩,⟨(R u65 Z851 65),Z5051,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5532 u106 106),Z1823,Z1823⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z5841,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z342 7),Z4665,(R (R Z7755 u28 28) u92 92),(R u7 Z342 7)⟩,⟨Z1072,Z5292,Z1072,Z1072⟩,⟨(R u71 Z2018 71),Z5625,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6853 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4844 u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1242 57),(R (R Z5384 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2268,(R Z5702 u100 100),Z2268,Z2268⟩,⟨Z3385,(R (R Z7072 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z689,Z4962,Z689,Z689⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5456,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2485,(R Z5776 u106 106),Z2485,Z2485⟩,⟨Z3663,Z7279,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R (R Z7357 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R Z5000 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R (R Z5476 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),(R (R Z5796 u43 43) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z269,(R Z4485 u100 100),(R (R Z7596 u28 28) u92 92),Z269⟩,⟨(R u84 Z904 84),Z5221,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,Z5563,Z1909,Z1909⟩,⟨Z2836,Z5861,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z405 1),Z4746,(R Z7783 u95 95),(R u1 Z405 1)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5321,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2055,(R Z5658 u100 100),Z2055,Z2055⟩,⟨(R u121 Z3057 121),Z6920,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z583,(R (R Z4870 u43 43) u107 107),Z583,Z583⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5405,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2336,(R (R Z5723 u43 43) u107 107),Z2336,Z2336⟩,⟨Z3447,(R (R Z7132 u28 28) u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4024,(R (R Z7447 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z783,(R Z5020 u106 106),Z783,Z783⟩,⟨Z1732,Z5494,Z1732,Z1732⟩,⟨Z2632,(R (R Z5812 u43 43) u107 107),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4556 u43 43) u106 106) u107 107),Z7678,(R u7 Z304 7)⟩,⟨Z969,(R Z5256 u100 100),Z969,Z969⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5587 u100 100),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2862,Z6742,Z2862,Z2862⟩⟩,⟨⟨Z453,Z4797,Z7827,Z453⟩,⟨(R u71 Z1174 71),(R Z5355 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5674 u43 43) u100 100) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z6972 u28 28) u92 92),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z623,Z4899,Z623,Z623⟩,⟨(R (R Z1392 u92 92) u95 95),Z5424,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2415,Z5745,Z2415,Z2415⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z4244,Z7480,Z88⟩,⟨Z806,Z5039,Z806,Z806⟩,⟨(R Z1787 u43 43),Z5515,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5829,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4613 u43 43) u107 107),(R (R Z7741 u28 28) u92 92),(R u71 Z330 71)⟩,⟨Z1044,(R (R Z5278 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1987 7),(R Z5611 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z6839 u28 28) u92 92) u95 95),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4829 u43 43) u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1219 84),Z5372,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2255,(R Z5690 u100 100),Z2255,Z2255⟩,⟨Z3353,(R Z7008 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨Z1557,(R (R Z5444 u100 100) u106 106),Z1557,Z1557⟩,⟨Z2454,(R Z5763 u106 106),Z2454,Z2454⟩,⟨Z3633,(R (R Z7250 u28 28) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4392,(R Z7538 u95 95),(R u84 Z181 84)⟩,⟨Z859,Z5056,Z859,Z859⟩,⟨Z1831,(R Z5544 u106 106),Z1831,Z1831⟩,⟨Z2758,Z5845,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z362 71),Z4674,(R (R Z7760 u28 28) u92 92),(R u71 Z362 71)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5630,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6859,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,(R Z4849 u106 106),Z547,Z547⟩,⟨(R u121 Z1265 121),(R (R Z5388 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2291 u106 106) u107 107),(R Z5706 u100 100),(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3412,Z7078,Z3412,Z3412⟩⟩,⟨⟨(R Z699 u94 94),(R Z4979 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z5460,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u110 Z2493 110),(R Z5780 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3691,(R (R Z7297 u28 28) u92 92),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37387 ok37387)
