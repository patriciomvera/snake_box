import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24364 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043645190834743672856) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 116556688949306) (lf 15369412773) (lf 15369412773)) (node (lf 6376005711) (lf 138000521019440) (lf 6376005711) (lf 6376005711)) (lf 1720444884563640414)) (node (node (lf 81000834017446539126980612) (lf 963875879145439260) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1117004865827848268) (lf 1433647) (lf 1433647)) (node (lf 991319) (lf 122054918258696) (lf 991319) (lf 991319)) (lf 3326251)) (node (node (lf 46731190509573) (lf 125355869110316) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974220062870) (lf 15436071014) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7181492323) (lf 130851950936086) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 4228128799) (lf 7822284278442500816950) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 1130534358420930582) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040902862) (lf 130854635290686) (lf 16040902862) (lf 16040902862)) (lf 1026938372113596502))) (node (node (node (lf 1204363) (lf 8412679151501408124952) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 125352782102586) (lf 11879637157) (lf 11879637157)) (node (lf 6510223437) (lf 16846225512) (lf 6510223437) (lf 6510223437)) (lf 3449251)) (node (node (lf 1302673) (lf 1008923970718318620) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1008922873220038740) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224275482) (lf 7010456379322219577356) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391803)) (node (node (lf 118209782210711) (lf 1116991671687921716) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823216705591) (lf 1130507969201946632) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099005867797004484) (lf 7231979445490303877146) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3441023)) (node (node (lf 14966579351) (lf 8043735279319965663286) (lf 14966579351) (lf 14966579351)) (node (lf 5436399625) (lf 1130494776672829472) (lf 5436399625) (lf 5436399625)) (node (lf 2023651) (lf 130855843250256) (lf 2023651) (lf 2023651)) (lf 15436177510))) (node (node (node (lf 4630814725) (lf 10201579544) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 9150539929242110165056) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 138003608223814) (lf 14295916739) (lf 14295916739)) (lf 3195157)) (node (node (lf 3288473613) (lf 868380) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 127552744914956) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 2214797321) (lf 954862085505450036) (lf 2214797321) (lf 2214797321)) (node (lf 175926223028256) (lf 16845471756) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108013067185963174) (lf 127554355527716) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 94567328989228)) (node (node (lf 106113677861009) (lf 1008906380545622070) (lf 106113677861009) (lf 106113677861009)) (node (lf 58829979623499) (lf 1130507971080994852) (lf 58829979623499) (lf 58829979623499)) (lf 8121147495) (lf 10200776728))) (node (node (node (lf 1122313) (lf 981884780365135900) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 12885770304) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 693629111150739464) (lf 6376054855) (lf 6376054855)) (lf 3211553)) (node (node (lf 14027071633) (lf 8412634126500250615852) (lf 14027071633) (lf 14027071633)) (node (lf 134153036538034) (lf 14630600794) (lf 134153036538034) (lf 134153036538034)) (node (lf 1008928926440472734) (lf 13153894420) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211615)) (node (node (lf 85232590957989897410068490) (lf 1035926878798266420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 138002668584980) (lf 5033746499) (lf 5033746499)) (node (lf 7181262891) (lf 114360618450986) (lf 7181262891) (lf 7181262891)) (lf 9329000506)) (node (node (lf 15235063971) (lf 1008911876090232890) (lf 15235063971) (lf 15235063971)) (node (lf 5167996941) (lf 1130531060959739942) (lf 5167996941) (lf 5167996941)) (lf 1153058410315284712) (lf 819738698957897752)))) (node (node (node (node (lf 548883) (lf 864774699795087384) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 117656200593466) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 1130534360165761072) (lf 7449731147) (lf 7449731147)) (lf 17249018081)) (node (node (lf 918813498284261508) (lf 105560230330396) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485359) (lf 963886875604074580) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 855758700689211400) (lf 8120967253) (lf 8120967253)) (lf 3260721)) (node (node (lf 1237015) (lf 94566456573996) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 16644030584) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007363) (lf 87971265249306) (lf 15504007363) (lf 15504007363)) (lf 3252619)) (node (node (lf 6375596059) (lf 8412580088802280210486) (lf 6375596059) (lf 6375596059)) (node (lf 1026932878448541828) (lf 1130496975293464602) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407076245678) (lf 122058944790596) (lf 131407076245678) (lf 131407076245678)) (lf 119856096428122))) (node (node (node (lf 1597587) (lf 8265123213309972791320) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 868410) (lf 15637815463) (lf 15637815463)) (node (lf 123709085556881) (lf 1130514569895690302) (lf 123709085556881) (lf 123709085556881)) (lf 3293449)) (node (node (lf 1433739) (lf 1026940568519524380) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 14227947604) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 7674539165976971395084) (lf 120410684874907) (lf 120410684874907)) (lf 3522875)) (node (node (lf 7896026205551489900678) (lf 8265006135112823734324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115691372719) (lf 1130525561388253192) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099005867796758692) (lf 909811792090808346) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 83572212072472)) (node (node (lf 35736342732825) (lf 9150539923744552026166) (lf 35736342732825) (lf 35736342732825)) (node (lf 663621) (lf 1130507970812559392) (lf 663621) (lf 663621)) (node (lf 2056403) (lf 882809985267433534) (lf 2056403) (lf 2056403)) (lf 9329164394))) (node (node (node (lf 11074117765) (lf 94565113888796) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 963875881829974080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 1130525565817438282) (lf 14430134419) (lf 14430134419)) (lf 3227927)) (node (node (lf 5435957257) (lf 136347898544156) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 1117010363385987158) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451359) (lf 1044917583901540372) (lf 69825364451359) (lf 69825364451359)) (lf 3244363)) (node (node (lf 10738671766) (lf 117659824472116) (lf 10738671766) (lf 10738671766)) (node (lf 106115691323553) (lf 1130517865075179532) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 96768163708966) (lf 7047274597) (lf 7047274597)) (lf 864790088797028363)) (node (node (lf 1008894837821472912) (lf 1035927976967716918) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 99740291179273090748661770) (lf 1130525563267301412) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523800663) (lf 8264916047727113371672))) (node (node (node (lf 106507) (lf 12214255644) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1116998269160849472) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 909801896485748744) (lf 122609976631447) (lf 122609976631447)) (lf 3195173)) (node (node (lf 1812111379) (lf 918828890439909420) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 125359358771296) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332689952801) (lf 15570108436) (lf 53332689952801) (lf 53332689952801)) (lf 3514795)) (node (node (lf 119857170497674) (lf 1116991672091082804) (lf 119857170497674) (lf 119857170497674)) (node (lf 14161584323) (lf 1130493676490096662) (lf 14161584323) (lf 14161584323)) (node (lf 876645) (lf 11811733552) (lf 876645) (lf 876645)) (lf 918839886428602432)) (node (node (lf 8338730055520019054755) (lf 1116998268757737530) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 16845717546) (lf 114912724082829) (lf 114912724082829)) (lf 2056411) (lf 100065759117336)))) (node (node (node (node (lf 1138821) (lf 8043735262827291246616) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 119853881704506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448523) (lf 2007110) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 253969) (lf 1008918473160097820) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 8265123246295321624660) (lf 4228243495) (lf 4228243495)) (node (lf 991329) (lf 8560172030501967134728) (lf 991329) (lf 991329)) (lf 3424565)) (node (node (lf 84023517546404981246148614) (lf 7084369478396991160372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559221) (lf 1130488177992351752) (lf 12953559221) (lf 12953559221)) (node (lf 7047258211) (lf 738675005982015514) (lf 7047258211) (lf 7047258211)) (lf 3449251)) (node (node (lf 10805829787) (lf 864791192469504054) (lf 10805829787) (lf 10805829787)) (node (lf 6912925767) (lf 1130511268944838682) (lf 6912925767) (lf 6912925767)) (node (lf 679987) (lf 13959299142) (lf 679987) (lf 679987)) (lf 119855223881739))) (node (node (node (lf 872488965) (lf 8486511163792654336024) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 136347898544186) (lf 15637815433) (lf 15637815433)) (node (lf 123159329751184) (lf 1130534361105285182) (lf 123159329751184) (lf 123159329751184)) (lf 3260685)) (node (node (lf 1695879) (lf 15033171996) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 981902373625217110) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305051) (lf 7674566187574735667212) (lf 15101305051) (lf 15101305051)) (lf 3375425)) (node (node (lf 13745439023113) (lf 918833287144243252) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935550622) (lf 1130485979237498892) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029942616103) (lf 114359947362336) (lf 61029942616103) (lf 61029942616103)) (lf 100059182235659)) (node (node (lf 87045020344130017658339344) (lf 963870384271835190) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 565257) (lf 1130517866417356832) (lf 565257) (lf 565257)) (node (lf 1728691) (lf 1044939574134489150) (lf 1728691) (lf 1728691)) (lf 774702701744455704))) (node (node (node (lf 1105927) (lf 981883680853491740) (lf 1105927) (lf 1105927)) (node (lf 94569476931722) (lf 981890280339488832) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531270608053633044) (lf 1130534362313244752) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195163)) (node (node (lf 9731940489) (lf 819749697295401004) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 123159932829786) (lf 12282388627) (lf 12282388627)) (node (lf 105785658223678075989245982) (lf 936833390257324052) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391829)) (node (node (lf 1269787) (lf 9150566944242804670516) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 137999044263956) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257893) (lf 111061815083046) (lf 15638257893) (lf 15638257893)) (lf 864791188308672523)) (node (node (lf 1008911880453030032) (lf 100064014712886) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 927853687049044106) (lf 16443031590) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130775) (lf 7822230218754297856024))) (node (node (node (lf 1155211) (lf 112155286781980) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 135254360342678) (lf 5903651732698609958920) (lf 135254360342678) (lf 135254360342678)) (lf 3227943)) (node (node (lf 14161207443) (lf 9150539918246993887276) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 15033417824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025113761) (lf 693636810684973078) (lf 123710025113761) (lf 123710025113761)) (lf 3457383)) (node (node (lf 15944730714125) (lf 981884780365168694) (lf 15944730714125) (lf 15944730714125)) (node (lf 1017928978064244931) (lf 16442900502) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 827437) (lf 130853695766576) (lf 827437) (lf 827437)) (lf 1035933476740448320)) (node (node (lf 12148056227) (lf 112157300195386) (lf 12148056227) (lf 12148056227)) (node (lf 114912724033677) (lf 1130514568553513002) (lf 114912724033677) (lf 114912724033677)) (lf 2105589) (lf 963853888912834584)))) (node (node (node (node (lf 1138823) (lf 9150539907251877609496) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 15033172026) (lf 12282290339) (lf 12282290339)) (node (lf 16040714443) (lf 16443375696) (lf 16040714443) (lf 16040714443)) (lf 3252619)) (node (node (lf 647215) (lf 1008922871206674460) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 981901275455766612) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 9395404812) (lf 1794139) (lf 1794139)) (lf 3359031)) (node (node (lf 118207768879251) (lf 819754096684089396) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1130496974085505032) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 104463939911706) (lf 128108474425541) (lf 128108474425541)) (lf 3416479)) (node (node (lf 10671579287) (lf 8486421108292781178934) (lf 10671579287) (lf 10671579287)) (node (lf 7047012421) (lf 1130525562596212762) (lf 7047012421) (lf 7047012421)) (node (lf 2007267) (lf 114362765934666) (lf 2007267) (lf 2007267)) (lf 15301640203))) (node (node (node (lf 1409392645) (lf 125354526933016) (lf 1409392645) (lf 1409392645)) (node (lf 127555161342088) (lf 8043735284817523802176) (lf 127555161342088) (lf 127555161342088)) (node (lf 6107619411) (lf 1130525565414785092) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 7600842271574581133446) (lf 15301640220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 1008923971389489238) (lf 12953460909) (lf 12953460909)) (node (lf 15101305037) (lf 9395814412) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 1677910025) (lf 8265096207105371308084) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 1130494775330652172) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 107763145932836) (lf 128108608643239) (lf 128108608643239)) (lf 229387)) (node (node (lf 87046201075363972785569808) (lf 9150566945342316298294) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 7047094281) (lf 1130496975964553252) (lf 7047094281) (lf 7047094281)) (node (lf 2007253) (lf 1071964470836248644) (lf 2007253) (lf 2007253)) (lf 954846689523630104))) (node (node (node (lf 581639) (lf 98964502642716) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 1008911878103760960) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098999269653364932) (lf 5682227753418909384712) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925)) (node (node (lf 10805715081) (lf 94565114003500) (lf 10805715081) (lf 10805715081)) (node (lf 169328347856916) (lf 125358956118106) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926708973774) (lf 936836688792256532) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391835)) (node (node (lf 50031738707987) (lf 1008905281033994292) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231053472) (lf 138000520839188) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449960547) (lf 130853024677926) (lf 7449960547) (lf 7449960547)) (lf 105557411708939)) (node (node (lf 2886000675) (lf 918839882200645690) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 137999849930790) (lf 1679437) (lf 1679437)) (lf 16577650871) (lf 8486313005409049673752))) (node (node (node (lf 1155085) (lf 475164) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 125358016593996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 712789) (lf 104462731952136) (lf 712789) (lf 712789)) (lf 3195179)) (node (node (lf 46732801122323) (lf 981879283881033772) (lf 46732801122323) (lf 46732801122323)) (node (lf 855784546461073558) (lf 136354743648356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9445746397716005126304) (lf 10066903062) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309935)) (node (node (lf 1279038238836817932) (lf 100062672142390) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840311491) (lf 137998776188950) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324303) (lf 111063425695806) (lf 69826438324303) (lf 69826438324303)) (lf 105561572507659)) (node (node (lf 12148121765) (lf 981901273039798330) (lf 12148121765) (lf 12148121765)) (node (lf 990906280989720716) (lf 1130534359763107882) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007229) (lf 1116976278525132824))))) (node (node (node (node (node (lf 286725) (lf 8486367048604578218008) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 981902372551442490) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 1130514568956166192) (lf 7449747535) (lf 7449747535)) (lf 1720444884563640382)) (node (node (lf 112711552868493) (lf 981890277923356700) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 136353133035596) (lf 3288719403) (lf 3288719403)) (node (lf 712729) (lf 127552476479496) (lf 712729) (lf 712729)) (lf 3178801)) (node (node (lf 46732801187861) (lf 126455380754476) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1117019159881777254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 855766397270605846) (lf 15504023779) (lf 15504023779)) (lf 3424627)) (node (node (lf 6375612447) (lf 7896071254737473241142) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 1130491477735243802) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902830) (lf 13153910852) (lf 16040902830) (lf 16040902830)) (lf 1035945571368353878))) (node (node (node (lf 1335435) (lf 117657945423896) (lf 1335435) (lf 1335435)) (node (lf 11208532105) (lf 126450951569466) (lf 11208532105) (lf 11208532105)) (node (lf 6510223377) (lf 16846274670) (lf 6510223377) (lf 6510223377)) (lf 3178761)) (node (node (lf 1433745) (lf 1026938369496236060) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 125358553464916) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224209946) (lf 7231817308207136849932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440955)) (node (node (lf 6715326495144419672198) (lf 98964502691892) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823216705567) (lf 137997836664840) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099005867797004452) (lf 7453340374375221149722) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473791)) (node (node (lf 14966841503) (lf 8265096208204882935862) (lf 14966841503) (lf 14966841503)) (node (lf 860231) (lf 1130496975696117792) (lf 860231) (lf 860231)) (node (lf 2023635) (lf 127558247841886) (lf 2023635) (lf 2023635)) (lf 1117019160754192486))) (node (node (node (lf 9463472261) (lf 94561892663324) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 954868682575216704) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 138004279394374) (lf 14295916691) (lf 14295916691)) (lf 3227925)) (node (node (lf 5435957261) (lf 136347495776284) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 9150621006130030886998) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 130851279847436) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 88520954929289) (lf 8043744285419708792884) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047604256) (lf 1130507969470382092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720846502) (lf 130852890460196) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 11543085067)) (node (node (lf 123708011454617) (lf 1026920777712959542) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979639883) (lf 1130511269615927332) (lf 58829979639883) (lf 58829979639883)) (lf 8121147479) (lf 1116976278524887064))) (node (node (node (lf 9739988966106397196292) (lf 1026920777309929500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703013) (lf 105561572851776) (lf 3288703013) (lf 3288703013)) (node (lf 6376054807) (lf 720650709317615624) (lf 6376054807) (lf 6376054807)) (lf 3244321)) (node (node (lf 14027202705) (lf 918828889097732140) (lf 14027202705) (lf 14027202705)) (node (lf 134152566751396) (lf 136354072559706) (lf 134152566751396) (lf 134152566751396)) (node (lf 1004422578034032798) (lf 573460) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277151)) (node (node (lf 86871821664394) (lf 12080463924) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570650179) (lf 138004682096660) (lf 5570650179) (lf 5570650179)) (node (lf 61030076801067) (lf 127554758180906) (lf 61030076801067) (lf 61030076801067)) (lf 475147)) (node (node (lf 11476983971) (lf 1026926274868150330) (lf 11476983971) (lf 11476983971)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (lf 140754200477940) (lf 7084369463003828371480)))) (node (node (node (node (lf 548899) (lf 7896125281440327368728) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1008926169741606970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 16443228222) (lf 6375989319) (lf 6375989319)) (lf 17249018049)) (node (node (lf 7527046280383705464964) (lf 12885426204) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 117661971955796) (lf 3154468903) (lf 3154468903)) (node (lf 991317) (lf 8560145008904202862600) (lf 991317) (lf 991317)) (lf 3309873)) (node (node (lf 47832447000599) (lf 136350985551916) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629402) (lf 1130480481410842632) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007331) (lf 7231844337501482516506) (lf 15504007331) (lf 15504007331)) (lf 3375481)) (node (node (lf 4228112407) (lf 864791191127326774) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 1130500273828397082) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407076245678) (lf 127556503011396) (lf 131407076245678) (lf 131407076245678)) (lf 14630469643))) (node (node (node (lf 1597603) (lf 8412697165899917639704) (lf 1597603) (lf 1597603)) (node (lf 15637733513) (lf 8456585274) (lf 15637733513) (lf 15637733513)) (node (lf 123159329751244) (lf 1130517868430622782) (lf 123159329751244) (lf 123159329751244)) (lf 3178765)) (node (node (lf 1695883) (lf 14630469660) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029675210) (lf 87970325725196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244351)) (node (node (lf 7896026205551422750854) (lf 105565196386356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 1130531058946473992) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 91270202834976) (lf 1892455) (lf 1892455)) (lf 83572212318232)) (node (node (lf 53328528777241) (lf 954863185017077814) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094341) (lf 1130511269347491872) (lf 7047094341) (lf 7047094341)) (node (lf 2056371) (lf 7674728344649111994430) (lf 2056371) (lf 2056371)) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 11543085084) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 8265123235300205346880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 1130534361910591562) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 3288604689) (lf 7527082324569524437036) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 136353804124246) (lf 12148170915) (lf 12148170915)) (node (lf 69825364418639) (lf 10334978068) (lf 69825364418639) (lf 69825364418639)) (lf 3293515)) (node (node (lf 10268885128) (lf 963869284760207412) (lf 10268885128) (lf 10268885128)) (node (lf 141300197744817) (lf 1130525561656688652) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032807) (lf 104464745218086) (lf 8121032807) (lf 8121032807)) (lf 12080021515)) (node (node (lf 1008911880453079192) (lf 126456051843126) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99740291233317385855918090) (lf 1130534359360454692) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8523800631) (lf 94568200896536))) (node (node (node (lf 221195) (lf 1116992771199516700) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 116561923440716) (lf 103915460059301) (lf 103915460059301)) (node (lf 135254830145746) (lf 999873890375335944) (lf 135254830145746) (lf 135254830145746)) (lf 3227941)) (node (node (lf 1812127763) (lf 7896161321232462676012) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 126458870415456) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510223393) (lf 15972810772) (lf 6510223393) (lf 6510223393)) (lf 3457381)) (node (node (lf 981871590588432522) (lf 864791188308705334) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 1130494776001740822) (lf 15235326147) (lf 15235326147)) (node (lf 876621) (lf 114361021104176) (lf 876621) (lf 876621)) (lf 954868679756480523)) (node (node (lf 1351717) (lf 105561572507706) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1130507971483648042) (lf 121509793849541) (lf 121509793849541)) (lf 2105595) (lf 819738703521300504)))) (node (node (node (node (lf 1204357) (lf 8265096191712208519192) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 14630469690) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966989007) (lf 2056262) (lf 14966989007) (lf 14966989007)) (lf 3195139)) (node (node (lf 385041) (lf 1035940071326973980) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 8412697198885266473044) (lf 7449468967) (lf 7449468967)) (node (lf 794649) (lf 936823494653034504) (lf 794649) (lf 794649)) (lf 3473717)) (node (node (lf 84023517546408279848181766) (lf 8043600170231632674868) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559213) (lf 1130491476527284232) (lf 12953559213) (lf 12953559213)) (node (lf 6778806309) (lf 91269800181786) (lf 6778806309) (lf 6778806309)) (lf 3539321)) (node (node (lf 10805829783) (lf 7896125297933001785398) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 137999044624410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 14898937926) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119856096591962))) (node (node (node (lf 1409359877) (lf 123155503644696) (lf 1409359877) (lf 1409359877)) (node (lf 96768164659336) (lf 8265060184905422045248) (lf 96768164659336) (lf 96768164659336)) (node (lf 123159329734800) (lf 134703328313412) (lf 123159329734800) (lf 123159329734800)) (lf 3293453)) (node (node (lf 1433759) (lf 1117015860944044060) (lf 1433759) (lf 1433759)) (node (lf 1369129474381430800) (lf 119861129461846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832853205) (lf 91268860657676) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 1677910037) (lf 112162266251316) (lf 1677910037) (lf 1677910037)) (node (lf 105565935485086) (lf 1130488178260787212) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731273252903) (lf 127554087092256) (lf 57731273252903) (lf 57731273252903)) (lf 105557411463179)) (node (node (lf 87046200935750735069642768) (lf 8265123229802647207990) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7046995977) (lf 1130525562998865952) (lf 7046995977) (lf 7046995977)) (node (lf 9224480056518695862450) (lf 936856480001867844) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 810731499300290584))) (node (node (node (lf 73735) (lf 1035926877187244060) (lf 73735) (lf 73735)) (node (lf 95668988559498) (lf 8486511185782886891584) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510330785989) (lf 1130534363252768862) (lf 121510330785989) (lf 121510330785989)) (lf 3244315)) (node (node (lf 10805715085) (lf 100067101294636) (lf 10805715085) (lf 10805715085)) (node (lf 819754100241744018) (lf 9150593986731289870426) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123710025195735) (lf 10737680404) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 50029725442067) (lf 981883683269722164) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231151792) (lf 137999446966292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16712016103) (lf 114360350015526) (lf 16712016103) (lf 16712016103)) (lf 12214255627)) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (node (lf 981897982156300426) (lf 16845684774) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712130743) (lf 7896017195049270280216))) (node (node (node (lf 1269899) (lf 116553870163996) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 981896877409255500) (lf 103915728511117) (lf 103915728511117)) (node (lf 135254830145686) (lf 87970057289736) (lf 135254830145686) (lf 135254830145686)) (lf 3260711)) (node (node (lf 14161240211) (lf 963864885371519020) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841239) (lf 1117015861346893920) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709890896033) (lf 87970996813846) (lf 123709890896033) (lf 123709890896033)) (lf 3457387)) (node (node (lf 18143888187405) (lf 1008906378532044854) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 630829) (lf 1071953475719970864) (lf 630829) (lf 630829)) (lf 105562445267008)) (node (node (lf 15369281699) (lf 13690830906) (lf 15369281699) (lf 15369281699)) (node (lf 121509793800333) (lf 1130517867088445482) (lf 121509793800333) (lf 121509793800333)) (lf 2105565) (lf 981868287690752024)))) (node (node (node (node (lf 1204359) (lf 954846692342661144) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1117015860944044090) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 16846028880) (lf 16040845519) (lf 16040845519)) (lf 3260675)) (node (node (lf 81605370723245044590002182) (lf 1035944469373550620) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1008922871877861460) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 76970511728652) (lf 52232909905947) (lf 52232909905947)) (lf 3408183)) (node (node (lf 100615985504407) (lf 864790088797077556) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244535) (lf 1130500272620437512) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 114359544709146) (lf 128108474425509) (lf 128108474425509)) (lf 3359103)) (node (node (lf 12819095707) (lf 918834386655871030) (lf 12819095707) (lf 12819095707)) (node (lf 4765294601) (lf 1130531060154433562) (lf 4765294601) (lf 4765294601)) (node (lf 2007251) (lf 127556905664586) (lf 2007251) (lf 2007251)) (lf 15301959780))) (node (node (node (lf 2483134469) (lf 126454038577176) (lf 2483134469) (lf 2483134469)) (node (lf 127555161325704) (lf 8265096213702441074752) (lf 127555161325704) (lf 127555161325704)) (node (lf 6107586627) (lf 1130534361507938372) (lf 6107586627) (lf 6107586627)) (lf 3260687)) (node (node (lf 1187857) (lf 125352782102556) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 123159664394326) (lf 11879686289) (lf 11879686289)) (node (lf 14832804045) (lf 111060070252556) (lf 14832804045) (lf 14832804045)) (lf 3547567)) (node (node (lf 18143619751945) (lf 8486457135990288580660) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 1130496974353940492) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 11006427172) (lf 131407277777063) (lf 131407277777063)) (lf 8455946251)) (node (node (lf 106113677910169) (lf 981884782781349942) (lf 106113677910169) (lf 106113677910169)) (node (lf 860169) (lf 1130500274499485732) (lf 860169) (lf 860169)) (node (lf 2007221) (lf 1044949469739221062) (lf 2007221) (lf 2007221)) (lf 963853888912588824))) (node (node (node (lf 1122439) (lf 100059450884124) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 125357211287616) (lf 3288703019) (lf 3288703019)) (node (lf 134155184283844) (lf 5903588682303826657288) (lf 134155184283844) (lf 134155184283844)) (lf 3490077)) (node (node (lf 11879456905) (lf 11543199788) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 1035947768177016922) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8265145767599913156766) (lf 11140382740) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440987)) (node (node (lf 85231410240267290920763402) (lf 125356405981236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620096835744) (lf 2007060) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7449960523) (lf 792726997603581994) (lf 7449960523) (lf 7449960523)) (lf 105562444922938)) (node (node (lf 11208532131) (lf 954868679756480570) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 1130514568285077542) (lf 44535388921925) (lf 44535388921925)) (lf 1117028512710705334) (lf 98966247473176))) (node (node (node (lf 42334217805837) (lf 136347495383068) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123788) (lf 126457528238156) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8120885333) (lf 107761266884616) (lf 8120885333) (lf 8120885333)) (lf 3244331)) (node (node (lf 29139004497941) (lf 119858310889516) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161190) (lf 15301853284) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1153045214430625952) (lf 114359276273686) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3342703)) (node (node (lf 1302559) (lf 12214288438) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 1130514567211335702) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324271) (lf 114361960628286) (lf 69826438324271) (lf 69826438324271)) (lf 14227767307)) (node (node (lf 11611185285) (lf 1026937269984591930) (lf 11611185285) (lf 11611185285)) (node (lf 1695823) (lf 16443113520) (lf 1695823) (lf 1695823)) (lf 1810621) (lf 83571339903000))))) (node (node (node (node (node (lf 286731) (lf 105563317338136) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 117654858416186) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214727) (lf 1130517867491098672) (lf 5302214727) (lf 5302214727)) (lf 1720444884563509310)) (node (node (lf 112711552835717) (lf 1008911876090232860) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 13691240524) (lf 3288719399) (lf 3288719399)) (node (lf 8120885273) (lf 130851011411976) (lf 8120885273) (lf 8120885273)) (lf 3211569)) (node (node (lf 46732801122309) (lf 11543593004) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638576050203) (lf 16643981418) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 8191210135125922136086) (lf 15369789635) (lf 15369789635)) (lf 3506547)) (node (node (lf 2080595991) (lf 8043645207327418089526) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839618) (lf 1130493676758532122) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407076245678) (lf 111063828348996) (lf 131407076245678) (lf 131407076245678)) (lf 117656200593419))) (node (node (node (lf 1597579) (lf 9150548914451132366872) (lf 1597579) (lf 1597579)) (node (lf 15637733541) (lf 15435874362) (lf 15637733541) (lf 15637733541)) (node (lf 12396644407632502292496) (lf 1130511271360757822) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211529)) (node (node (lf 1695889) (lf 14362001436) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1026937271729553492) (lf 12819226791) (lf 12819226791)) (node (lf 1558295504352788506) (lf 693631313126834188) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473723)) (node (node (lf 7895918115861830975622) (lf 7822284277342989189172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 96114251527134608856825886) (lf 1130514566271811592) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9003056068993060733092) (lf 8781505947684724785178) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3539327)) (node (node (lf 8191210140627843104918) (lf 954863183674900534) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 581641) (lf 1130500274231050272) (lf 581641) (lf 581641)) (node (lf 2023603) (lf 130856782774366) (lf 2023603) (lf 2023603)) (lf 868363))) (node (node (node (lf 11074084997) (lf 864785690750451740) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8265105220901695832128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 138004682096710) (lf 14698602707) (lf 14698602707)) (lf 3162391)) (node (node (lf 2214731785) (lf 16643981340) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 1035945570495938646) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451415) (lf 8781505939988143390732) (lf 69825364451415) (lf 69825364451415)) (lf 3293511)) (node (node (lf 87971199107208) (lf 8265105214304626065460) (lf 87971199107208) (lf 87971199107208)) (node (lf 175926222913568) (lf 137998105100300) (lf 175926222913568) (lf 175926222913568)) (node (lf 1908841) (lf 1071946878650204196) (lf 1908841) (lf 1908841)) (lf 11543863340)) (node (node (lf 123708011454609) (lf 125356540198966) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 137999715713060) (lf 58829979607107) (lf 58829979607107)) (lf 8121147447) (lf 83571339657240))) (node (node (node (lf 10268778629) (lf 1035927976698888220) (lf 10268778629) (lf 10268778629)) (node (lf 97318390292645) (lf 136352327729216) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839052823) (lf 9126969352) (lf 5839052823) (lf 5839052823)) (lf 3277089)) (node (node (lf 1204243) (lf 112161729380396) (lf 1204243) (lf 1204243)) (node (lf 134153036538020) (lf 14630764634) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843297) (lf 13556596756) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 136351522422836) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1130488178931875862) (lf 6644392003) (lf 6644392003)) (node (lf 61030076604459) (lf 130853293113386) (lf 61030076604459) (lf 61030076604459)) (lf 136348770959418)) (node (node (lf 12013887651) (lf 105560230330426) (lf 12013887651) (lf 12013887651)) (node (lf 5436448781) (lf 1130500274902138922) (lf 5436448781) (lf 5436448781)) (lf 136905708437736) (lf 7527091320773662916632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112160387203096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1026940568519524410) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 16845881406) (lf 7449731143) (lf 7449731143)) (lf 17248821441)) (node (node (lf 918828891648401546) (lf 1116998268757737500) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228243499) (lf 9150548947436481200212) (lf 4228243499) (lf 4228243499)) (node (lf 696345) (lf 882780298453483528) (lf 696345) (lf 696345)) (lf 3375413)) (node (node (lf 84022336846697872777953286) (lf 11543756844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1414164371814563866) (lf 137997836255240) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1035953273856082082) (lf 720660607472500762) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408249)) (node (node (lf 6375596055) (lf 105565330604086) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276964839556) (lf 16845586458) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 974931) (lf 130855037943876) (lf 974931) (lf 974931)) (lf 14630871130))) (node (node (node (lf 7158066364012550996100) (lf 9150566928849641881624) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879620745) (lf 16643981370) (lf 11879620745) (lf 11879620745)) (node (lf 1008921229322190992) (lf 1130525565012131902) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195149)) (node (node (lf 1302663) (lf 1117012562409111580) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 14228111444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675162) (lf 7231844329804901122060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277119)) (node (node (lf 1253401) (lf 9150449850652492824628) (lf 1253401) (lf 1253401)) (node (lf 864796144030826654) (lf 1130534357481406472) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029942616163) (lf 104464342564896) (lf 61029942616163) (lf 61029942616163)) (lf 963853892201398296)) (node (node (lf 53330676293661) (lf 8043744286519220420662) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436383241) (lf 137999447277600) (lf 5436383241) (lf 5436383241)) (node (lf 1859795) (lf 936853181466984510) (lf 1859795) (lf 1859795)) (lf 16644137080))) (node (node (node (lf 13221798021) (lf 819754091852234780) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 8412697187890150195264) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933397) (lf 1130525566220091472) (lf 5704933397) (lf 5704933397)) (lf 3293463)) (node (node (lf 5436088337) (lf 810742498040643628) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 14362329174) (lf 12148170899) (lf 12148170899)) (node (lf 105784551419033653416149022) (lf 882790193923571732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 87971199107208) (lf 8265123228703135580212) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115557105825) (lf 1130534357749841932) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 107763280150566) (lf 8121032805) (lf 8121032805)) (lf 1116991671687872519)) (node (node (lf 1008911880453079184) (lf 1035927978309894198) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99740291233317385788735498) (lf 1130496976098770982) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986798679) (lf 9150359763266782461976))) (node (node (node (lf 352267) (lf 100064014286876) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8043744298613848326220) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060220809366) (lf 5682272789415183171592) (lf 122060220809366) (lf 122060220809366)) (lf 3162407)) (node (node (lf 10403111059) (lf 954857686116761644) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 15033253984) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025212113) (lf 1071961172301299732) (lf 123710025212113) (lf 123710025212113)) (lf 3539301)) (node (node (lf 18143888236565) (lf 954863182198292534) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 1130496975025029142) (lf 14161633475) (lf 14161633475)) (node (lf 876589) (lf 122057602613296) (lf 876589) (lf 876589)) (lf 981890281211904064)) (node (node (lf 10773348923200854310916) (lf 981896874993221690) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713566560397) (lf 1130511270018580522) (lf 112713566560397) (lf 112713566560397)) (lf 2056413) (lf 864774695634288664)))) (node (node (node (node (lf 1335429) (lf 8486457120597125791768) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 1117012562409111610) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16040730831) (lf 16443326538) (lf 16040730831) (lf 16040730831)) (lf 3219847)) (node (node (lf 647185) (lf 13690830876) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 991257) (lf 1044909887320539144) (lf 991257) (lf 991257)) (lf 3506485)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 747682205236772890) (lf 6778560549) (lf 6778560549)) (lf 3187075)) (node (node (lf 12819112095) (lf 8043699250522946633782) (lf 12819112095) (lf 12819112095)) (node (lf 5436399685) (lf 1130514567479771162) (lf 5436399685) (lf 5436399685)) (node (lf 2023669) (lf 15570108486) (lf 2023669) (lf 2023669)) (lf 15033171979))) (node (node (node (lf 2483101701) (lf 9150593950447406153752) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342116) (lf 112163071557696) (lf 127555161342116) (lf 127555161342116)) (node (lf 1728595) (lf 138001863196740) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 1695903) (lf 123153758814236) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 981902374967394390) (lf 11879702701) (lf 11879702701)) (node (lf 14832853197) (lf 7453250294686092181516) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 18143619768329) (lf 7896161325630509187124) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144030826654) (lf 1130491476795719692) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808136231) (lf 8560226086891635212320) (lf 61029808136231) (lf 61029808136231)) (lf 105562444922908)) (node (node (lf 87046201075363972919820304) (lf 8486484158687564480566) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 860241) (lf 1130534359092019232) (lf 860241) (lf 860241)) (node (lf 2040053) (lf 999906875724578884) (lf 2040053) (lf 2040053)) (lf 83566776254488))) (node (node (node (lf 188423) (lf 12080021532) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 134155184283858) (lf 1130534363923857512) (lf 134155184283858) (lf 134155184283858)) (lf 3277083)) (node (node (lf 11879456909) (lf 918828887084318764) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 1008926171754922074) (lf 29140480991253) (lf 29140480991253)) (node (lf 123710025162959) (lf 882793492458504212) (lf 123710025162959) (lf 123710025162959)) (lf 3342681)) (node (node (lf 50031738724379) (lf 123157382692916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231151776) (lf 137999849668628) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016101) (lf 122056931524646) (lf 16712016101) (lf 16712016101)) (lf 1116992772475125814)) (node (node (lf 2617548835) (lf 12214845494) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 1130507971215212582) (lf 981896882577490058) (lf 981896882577490058)) (lf 16577781975) (lf 8043591147639215128600))) (node (node (node (lf 1400971) (lf 119852807700508) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 123158993305676) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 7674566185375712411656) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309863)) (node (node (lf 945853788618670227) (lf 117659287601196) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153045214564942032) (lf 91269531746326) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162479)) (node (node (lf 1279039888305635348) (lf 1026920777309962294) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6778691653) (lf 1130507970141470742) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 107764890763326) (lf 1957999) (lf 1957999)) (lf 12885426187)) (node (node (lf 99517413499043) (lf 112158642372666) (lf 99517413499043) (lf 99517413499043)) (node (lf 990906280989769868) (lf 1130525563669954602) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105533) (lf 83569997725720)))) (node (node (node (node (lf 1335431) (lf 8043744270026546003992) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 123153758814266) (lf 15503646887) (lf 15503646887)) (node (lf 1071978771065200842) (lf 16846143582) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 3293443)) (node (node (lf 1187979) (lf 14227767324) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 123159530176596) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 6272586616372495335436) (lf 52232909840411) (lf 52232909840411)) (lf 3424567)) (node (node (lf 118209782161559) (lf 954862082686664756) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823350956091) (lf 16442785800) (lf 69823350956091) (lf 69823350956091)) (node (lf 125909316706469) (lf 122056126218266) (lf 125909316706469) (lf 125909316706469)) (lf 3383707)) (node (node (lf 14966579355) (lf 112162400469046) (lf 14966579355) (lf 14966579355)) (node (lf 663623) (lf 1130534358689366042) (lf 663623) (lf 663623)) (node (lf 2007219) (lf 122059750096976) (lf 2007219) (lf 2007219)) (lf 125352782102539))) (node (node (node (lf 2483200005) (lf 10201415704) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 954868681233039424) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 138002265882694) (lf 14430150867) (lf 14430150867)) (lf 3293455)) (node (node (lf 1140957193) (lf 15435874332) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 9150593984532266614870) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 114358605185036) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 2214797333) (lf 116560312827956) (lf 2214797333) (lf 2214797333)) (node (lf 1441187619047604256) (lf 1130500272888872972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365787996386) (lf 114360215797796) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 864785695783780396)) (node (node (lf 123705863954585) (lf 123157516910646) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 16443015204) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1008889885857382424))) (node (node (node (lf 1237127) (lf 864791188308672540) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1026926276613275712) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 76974940848136) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 14026940553) (lf 8265006130714777223212) (lf 14026940553) (lf 14026940553)) (node (lf 169328347742228) (lf 126458467762266) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008928926708973726) (lf 11811553300) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490139)) (node (node (lf 85232590831888008332066826) (lf 1026919679543509044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 2056212) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 104465013653546) (lf 7449960491) (lf 7449960491)) (lf 119855827861562)) (node (node (lf 11476967587) (lf 963875879145439290) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1130517866820010022) (lf 44535388921869) (lf 44535388921869)) (lf 2039929) (lf 9150395792063801491480))) (node (node (node (lf 80999653353768227677749252) (lf 8456192028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 1035940072937799756) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 794711) (lf 9127378952) (lf 794711) (lf 794711)) (lf 3260715)) (node (node (lf 46731190542357) (lf 123156845821996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161174) (lf 15435907174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1859683) (lf 122055857782806) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 2214846491) (lf 1116992771199549494) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 1130517865746268182) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503516619794991923246) (lf 122058542137406) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116556688949259)) (node (node (lf 15369347237) (lf 14227767354) (lf 15369347237) (lf 15369347237)) (node (lf 5436465227) (lf 16845766704) (lf 5436465227) (lf 5436465227)) (lf 1153058959936684220) (lf 7822284261949826400280))))) (node (node (node (node (node (lf 286739) (lf 9150449835259330035736) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 14362001466) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989323) (lf 1130525564072607792) (lf 6375989323) (lf 6375989323)) (lf 1720444884026638398)) (node (node (lf 774698310208405636) (lf 1035933474257109020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 8265105231896812109908) (lf 4228259887) (lf 4228259887)) (node (lf 794709) (lf 7231979435594699227144) (lf 794709) (lf 794709)) (lf 3244337)) (node (node (lf 83418980732527781374738436) (lf 1116987273641803820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 1032298) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 882787995034877974) (lf 15369789603) (lf 15369789603)) (lf 3539315)) (node (node (lf 4228112411) (lf 8265006136212335362102) (lf 4228112411) (lf 4228112411)) (node (lf 954875284410613892) (lf 1130494776270176282) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040706222) (lf 114362363281476) (lf 16040706222) (lf 16040706222)) (lf 1035947770391609434))) (node (node (node (lf 1335443) (lf 963853891597418520) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 126452293746746) (lf 11879637129) (lf 11879637129)) (node (lf 123709085573325) (lf 138001460543550) (lf 123709085573325) (lf 123709085573325)) (lf 3227913)) (node (node (lf 1302667) (lf 1008926169741606940) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 122610245066907) (lf 7453178237092054122508) (lf 122610245066907) (lf 122610245066907)) (lf 3506491)) (node (node (lf 7896026202252887867526) (lf 8043645206227906461748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96114251527134608588390430) (lf 1130517864806744072) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099004218327990436) (lf 882790194058133530) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 9328361479)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 16845635616) (lf 7047012361) (lf 7047012361)) (node (lf 2056419) (lf 130857453863016) (lf 2056419) (lf 2056419)) (lf 1138794))) (node (node (node (lf 13221568645) (lf 1008900880973791260) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 117660629778496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 1130517869235929162) (lf 14430134467) (lf 14430134467)) (lf 3211543)) (node (node (lf 3288473609) (lf 1032220) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 14362165334) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451407) (lf 10066509844) (lf 69825364451407) (lf 69825364451407)) (lf 3195211)) (node (node (lf 87971199107208) (lf 8412679166894570913844) (lf 87971199107208) (lf 87971199107208)) (node (lf 106115691421873) (lf 1130514566540247052) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500755045) (lf 93469628776486) (lf 66527500755045) (lf 66527500755045)) (lf 94567329153068)) (node (node (lf 864779649745617040) (lf 1026920779055136822) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99739700883462732043010058) (lf 1130514568150859812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800679) (lf 7084324427007554584600))) (node (node (node (lf 684626317392527492) (lf 100062672109596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 12885934144) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232641372183) (lf 74771488473096) (lf 52232641372183) (lf 52232641372183)) (lf 3178789)) (node (node (lf 1543675923) (lf 9150503889449974857772) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1117012562812010586) (lf 1499191) (lf 1499191)) (node (lf 6510338081) (lf 13959299092) (lf 6510338081) (lf 6510338081)) (lf 3342687)) (node (node (lf 119857371897994) (lf 12080627764) (lf 119857371897994) (lf 119857371897994)) (node (lf 13624713411) (lf 1130491477466808342) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 1071950177185087530) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 8456192011)) (node (node (lf 15235113123) (lf 12885426234) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 16443064362) (lf 114912724082885) (lf 114912724082885)) (lf 140754200461544) (lf 8412535036313332006936)))) (node (node (node (node (lf 1106053) (lf 7896161310237346398232) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1035947767908483130) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449862223) (lf 16443277380) (lf 7449862223) (lf 7449862223)) (lf 141303889002688)) (node (node (lf 139271) (lf 105561572507676) (lf 139271) (lf 139271)) (node (lf 7449468971) (lf 963886876946251860) (lf 7449468971) (lf 7449468971)) (node (lf 8120868889) (lf 7674728314962298044424) (lf 8120868889) (lf 8120868889)) (lf 3391797)) (node (node (lf 84023517438318590189256710) (lf 819754092120686644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1414162721943142426) (lf 1130485978969063432) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 7674566195271317061658) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 6375858207) (lf 9150449851752004452406) (lf 6375858207) (lf 6375858207)) (node (lf 6912794691) (lf 1130507970409906202) (lf 6912794691) (lf 6912794691)) (node (lf 974899) (lf 13556596806) (lf 974899) (lf 974899)) (lf 119855828156506))) (node (node (node (lf 1089541) (lf 981868290106933272) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 1032250) (lf 15637717129) (lf 15637717129)) (node (lf 114912791199888) (lf 1130531062570352702) (lf 114912791199888) (lf 114912791199888)) (lf 3244301)) (node (node (lf 1433735) (lf 1035951066443415580) (lf 1433735) (lf 1433735)) (node (lf 1369121227842879504) (lf 1117009264277127252) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9224362949183415074970) (lf 720652910891106316) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3350935)) (node (node (lf 18143619768341) (lf 864790092957876276) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550638) (lf 137998104690700) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029942616135) (lf 10737991712) (lf 61029942616135) (lf 61029942616135)) (lf 100059182235655)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (node (lf 860229) (lf 1130514567882424352) (lf 860229) (lf 860229)) (node (lf 1859763) (lf 999903577189695550) (lf 1859763) (lf 1859763)) (lf 1032203))) (node (node (node (lf 882795696314450053) (lf 954862082686615580) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 95669055742090) (lf 119859653066816) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704818709) (lf 1130531063778312272) (lf 5704818709) (lf 5704818709)) (lf 3326231)) (node (node (lf 5436219409) (lf 9150395803058917769260) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1008926170412744794) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424664121374) (lf 84667093172244) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833)) (node (node (lf 10738671752) (lf 119858847760436) (lf 10738671752) (lf 10738671752)) (node (lf 141300197630113) (lf 137998775795732) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 11140644902) (lf 136904835916005) (lf 136904835916005)) (lf 98964502642699)) (node (node (lf 8265006124671624741008) (lf 12214681654) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8043708269824413548682) (lf 1130500274633703462) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791) (lf 810731499703140376))) (node (node (node (lf 614411) (lf 105557411708956) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 117661435084876) (lf 103915460059277) (lf 103915460059277)) (node (lf 1108007568553951382) (lf 82472499068936) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211559)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 136354475212896) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490641) (lf 84672461881366) (lf 141302345490641) (lf 141302345490641)) (lf 3424615)) (node (node (lf 18143888236557) (lf 963870381587251254) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 1130500273559961622) (lf 15235375299) (lf 15235375299)) (node (lf 827469) (lf 127555160834096) (lf 827469) (lf 827469)) (lf 1008911876090232843)) (node (node (lf 11611185315) (lf 1035940071326974010) (lf 11611185315) (lf 11611185315)) (node (lf 121510062301381) (lf 138000118366250) (lf 121510062301381) (lf 121510062301381)) (lf 2056381) (lf 954846689523875864)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 119855223881786) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 16845979722) (lf 14966972619) (lf 14966972619)) (lf 3227907)) (node (node (lf 385055) (lf 981901273039798300) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 9150566961834990714964) (lf 11879702699) (lf 11879702699)) (node (lf 12691900407449786155032) (lf 8560226073697495678984) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 3522869)) (node (node (lf 100615582834835) (lf 9150404814656219037748) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565801316524) (lf 1130494775062216712) (lf 105565801316524) (lf 105565801316524)) (node (lf 13134550210374361710628) (lf 765696603746287642) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3219847)) (node (node (lf 14966595743) (lf 8412634131997808754742) (lf 14966595743) (lf 14966595743)) (node (lf 581701) (lf 1130517866014703642) (lf 581701) (lf 581701)) (node (lf 2056437) (lf 15972810822) (lf 2056437) (lf 2056437)) (lf 123153758814219))) (node (node (node (lf 4630585349) (lf 1008889887871205400) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 7896161332227578953792) (lf 127554490237064) (lf 127554490237064)) (node (lf 6107603027) (lf 1130517868833275972) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 1695919) (lf 125351439925276) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 8412724221582542372950) (lf 12953460911) (lf 12953460911)) (node (lf 15101305045) (lf 107761535320076) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 2214797335) (lf 8043735278220454035508) (lf 2214797335) (lf 2214797335)) (node (lf 105015575691422) (lf 1130493675819008012) (lf 105015575691422) (lf 105015575691422)) (node (lf 108203214782563847118798918) (lf 91270471270436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 119856096296988)) (node (node (lf 87046201075363972919787536) (lf 119858981978166) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 663561) (lf 1130494776941264932) (lf 663561) (lf 663561)) (node (lf 2007269) (lf 1044942872669372484) (lf 2007269) (lf 2007269)) (lf 864774695634042904))) (node (node (node (lf 319495) (lf 1116991671687872540) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9150593972437638709312) (lf 26941055131685) (lf 26941055131685)) (node (lf 134154714497220) (lf 630578715964833800) (lf 134154714497220) (lf 134154714497220)) (lf 3375389)) (node (node (lf 14026940557) (lf 981879282807029804) (lf 14026940557) (lf 14026940557)) (node (lf 169328347856932) (lf 1026940568922259546) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025162911) (lf 87965628104724) (lf 123710025162911) (lf 123710025162911)) (lf 3359067)) (node (node (lf 50031738740763) (lf 9150593965840568942644) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595480224) (lf 138000118136852) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136355080093924) (lf 127554489745446) (lf 136355080093924) (lf 136355080093924)) (lf 105557411708935)) (node (node (lf 2885984291) (lf 1116992771602710582) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 1130511269750145062) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781943) (lf 8264952076524132401176))) (node (node (node (lf 1663115) (lf 125351036928028) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 1026932872340865100) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510272597) (lf 91268592222216) (lf 6510272597) (lf 6510272597)) (lf 3162411)) (node (node (lf 29139004465171) (lf 8412697176895033917484) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968320663) (lf 15301689444) (lf 135801968320663) (lf 135801968320663)) (node (lf 1153045214564941984) (lf 107762206408726) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 1279039888305635340) (lf 1035927976698921014) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 117111747289283) (lf 1130511268676403222) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826438324327) (lf 12751257662) (lf 69826438324327) (lf 69826438324327)) (lf 1116998270033264704)) (node (node (lf 125905692565667) (lf 963886874261880890) (lf 125905692565667) (lf 125905692565667)) (node (lf 990904631520952460) (lf 1130531061228175402) (lf 990904631520952460) (lf 990904631520952460)) (lf 2007261) (lf 10201022488)))) (node (node (node (node (lf 1597575) (lf 8265105198911463276568) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 15301640250) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 16443572328) (lf 1712209) (lf 1712209)) (lf 3318163)) (node (node (lf 1187975) (lf 116556688949276) (lf 1187975) (lf 1187975)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275530) (lf 84671790792716) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359035)) (node (node (lf 118209782145171) (lf 12080070708) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 16845438984) (lf 69823350956087) (lf 69823350956087)) (node (lf 128108474179749) (lf 127553684439066) (lf 128108474179749) (lf 128108474179749)) (lf 3408255)) (node (node (lf 12819095703) (lf 918834387998048310) (lf 12819095703) (lf 12819095703)) (node (lf 7047094343) (lf 1130493677161185312) (lf 7047094343) (lf 7047094343)) (node (lf 2056439) (lf 127557308317776) (lf 2056439) (lf 2056439)) (lf 15435874315))) (node (node (node (lf 4630683653) (lf 136349643374616) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 116561118134336) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 138002668585030) (lf 14698586323) (lf 14698586323)) (lf 3178773)) (node (node (lf 2214731789) (lf 126452293746716) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 125358687682646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 122055186694156) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 1677893641) (lf 9150539922645040398388) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028272) (lf 16442818572) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 122056797306916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1035922481624170540)) (node (node (lf 123708011454623) (lf 9150593966940080570422) (lf 123708011454623) (lf 123708011454623)) (node (lf 50032947060803) (lf 16845668388) (lf 50032947060803) (lf 50032947060803)) (lf 8523817079) (lf 1035911484024258584))) (node (node (node (lf 1368199) (lf 954863182198259740) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 126456722931776) (lf 3020251173) (lf 3020251173)) (node (lf 6376054867) (lf 675614712372822024) (lf 6376054867) (lf 6376054867)) (lf 3178785)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (node (lf 1098981675319574692) (lf 1035947769519194202) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008928926708908190) (lf 12751192084) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539291)) (node (node (lf 85232590957989897477251082) (lf 126455917625396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 138001460477972) (lf 5033730115) (lf 5033730115)) (node (lf 7181459499) (lf 11409080362) (lf 7181459499) (lf 7181459499)) (lf 119856096297018)) (node (node (lf 12013838499) (lf 981890277923356730) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 1130525563401519142) (lf 42336231399437) (lf 42336231399437)) (lf 206716307161192) (lf 810731504266543128))) (node (node (node (lf 81000833945388945089052676) (lf 954868679756480540) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580074636) (lf 13691076684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8120967255) (lf 114358336749576) (lf 8120967255) (lf 8120967255)) (lf 3309867)) (node (node (lf 46732801155093) (lf 1026915280154820652) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 136354877866086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6913040483) (lf 127553416003606) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 2214846487) (lf 100064014319670) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 1130525562327777302) (lf 117111747289221) (lf 117111747289221)) (node (lf 13503584176538449985582) (lf 127556100358206) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1008923970718318603)) (node (node (lf 12148056197) (lf 1117009263874179130) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 1130507971886301232) (lf 5436465223) (lf 5436465223)) (lf 69826438225983) (lf 7896071238244798824472))))))
set_option maxRecDepth 524288 in
private def p24364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ac5fe8c230e8e096474c8b329d4305f40b7809b00fe3a7631a87150c553a4674e808f1d222c6474fc3a517dd3a4603a82a1049e3a4472d4e9d833e01742f785eb1d3a01d4150824f04a60ccc72d801501a2019c0a1835a9d3b023c2cf85a70a86067c0b58e9917113a6e0388043010d3a662f48add144a055445e4e39882238e274bc409081a30f274ac6191d2718e404d4e9180e20a84127826d04653a3e33a86e50d893a3657e8a2504820aba745c097055d3a2602b805917b13a1e2b28afc9d0b0844741c1d304a53a060ec82109c7301c42f48e389cff09045124e778bde17ac2d5859f05fe0d6c197473f86c2119c1c9416b80e605aa047cc23054a023c72d8e770e7e05ec19b821d17fa2d0412c874792063a04482473f984639dc0478e5b054a017c73f819506660cdc17a821d17fa2d0419c85e904b239ec1fd8403081e1cfc05c80e1038a137c626473f8e8e1d042bb873e9d0315dc4864e7f854a17bc2f5835b065e0ccc17a81a317fa0a3c0368b4104b2030460e8b73081e015473ec09b0c6a184434182ae9cf701b412c80c11cd939e62068c409cef023c72d8e3317d139d6324810c9ce717a4201840f17e637345fa4e7180c600040864e6f80fa0ab4734c62d0d0b1c5c342461f80ee104405c409192f6234c12089ce811f023c15280711cc6308c2f785eb012205ec0d1819f033606541ad832f05ce088c5b9861f17f9375e37a809a8c3f148430f40f581ea026a5cdc7090c911bd6324868b8e1218e230fcb1f00aa0a240638ba7171a39a409a80eb01eb18ec6f2810c81230a9470b808f00e2398c02f8c230bde17ac199833701720ce41ad82f51c5e03d412a8090812f187c345409187f617a46eb8091012e39bc73882ad0d06184437a8e73082e2e6c0c28b7b0aca28a40ab8ae097372e545c985650afa08942978b9a9ce739cc5cc818d16c939ce0c2818916fd375e5fe852107f639b406385e90446089410e8b1116460dc459584111bae14bc56e4e6d8512389402a8e1b80b22de2290c06b00da2e221b8c0cf018e2c9a07ac1db009201c42f785ab0b52169c2cb808b05c203d410581e1044a0de4290408f854a01c4731805f184617bc2d585a904ee386c0478333066e0ce417a8e17017238bc07a8e6d17d22dcc5fe8b8d051e061403583fb00e216a42d380551c4a033c0638c1b163e010c208808b03c20fc41b84e71971606145b74e6f971206145b64e6d97fa39ae5df825717d1399e38a8644811f2efc0478bfc9ccb015401a80c5026a388e031809b1c46188a047cc23054a01c47318be903ae06540cd819f034605ec05a85ef04ee095c73380710bd2023c06580cf1cca2ec471c8bae9ccf0a3c0368e670d06184431a8e6996e6307402a840f0135399e14782ae9ccb0a3c03685e90812159447c82450cf2185431b809b01962e0c24e8bb29c3700542f782a500e2398c13b82191c36021a70bc5ef0bd602840698e1697872f0c58a839b1789398e0f182529cc314ac1c94e319c520ce4173832e9c4317a47108e2518a2387c7184deb855a37ac1074e5f8e2a19b272ec7170ca1396e2f78e5984f609fc03a82a11ca9395e13f8e5583ba094a729c3ed07d2311461d839518a1394638b86369c9f065414d83490665393632f81b29c9303ac02a8e489c3b16ac2cf805d00be0bfc70e4e4b8c22188c0314e498c6a18dc31c86110c2a186432f86510c9206cc0ae84bf021d391e0cd8e149c8b01240434e43841e390632586f70ce538fe08680631c7b191438a86229c771984320c7170c8138ce03a8e329c730fa41e94e378c3e19d271ac6750136187c31e416b8bd205aa719c2a1049d38c66e68c529c5f17a4716c07302cd38ae039816a9c5307641074e278bd2059a0b5c0ed02d53896156809b0d06388e38a86349c43033c15686830c2218d404d83ff18892d8e0b68b629c3f102c6224e1d815a02bc19b4e1b8142386605183369c2f0d6c1994e158bd23716039816a866316fc6e2432f866202cc1974e138552162c05a83329c03380434f45e38b72178a2c8c30b0b221282708c11d05fd383e0aa81749c1b16fc3024e0b85b23826386868f8e321a3a6fec5d31bf9381e2c882d89c0b172c302469986820bc435886918e3a1a62310c6910682188435a4e038e36380638e868c9bff0b0416c4dfd8c1637ee2da85e28e071c0c2c946d78dae1c7432b4df98e3a1b5a6fbc6210d3a0bc26fac6591be71c443484433804e00a4286424b8542092a215c42b014a10ca6f8c5b70a4137be2e5831f05dd09ae0ee826b0495179e30485e69927379c64b83a3192537b61578deb8cda1c543414de9862617f26f3c3b5073a32526f2c6f70c95078605580b10059077e0ef81e10b65378e06c81930286071a6f0c41b0171377e25c83f49bbb182c2f34ddb8b9e17926ecc0d90326050c0e44dd78932373426e41d189720fe20e5c1d10142072a6eac5b50bcd374e2788dd1882610c26e7c29d0b1111ce23985a308d913be2f585ed09f513b627784ed0bf91376592849d16510f3e03b8367079d136626e80b509b137360cb84f10826137a6e5c05b01ba019a1e7c3e708220f3a6e4c1e30495166e2d4859b1b8f12e42fe4dc58bbe180c3858dc38e3a1c6a0b2c0f302c937062208443005936fe163831b061136f60f1829f043d291624084911489) (q (ReplayFast.packedGroup 6 0x94a72dc67f001a389e372861c9c2f05ac05a819d0b0e2dfc2ff8b8096a3004c0b44a638dee18ea468c8d116ce050458748d1827204dc58947418b7e177a387c71f0db31c6436c46d18e221c3a365c63d0135059e38c86d0812b0b0c16c40918bd2024446880950d962e340b5874117fe2dd402a81671752032c0bf8b51016602d40ce8c2d14c62fac1298e6300562f541eb8285185201bc2038e7c94c7298c709c5871861298e2078a6296a31b2c7134a63850601b475941678d9617a40b349d184a62faa3a0c16b0d9617bc2f485eb13a2298c5a8874094c716ac2cf82fc93a316ac2cf898b85fa242619c898b1dce28aa3a0c98b13c91b2e2f7807500e209ec3a0461580ae38a41078e83171102564688edb0c32025475c8332812b234404886cb1716384c5c3828500ae025472d80710c323b6c2f785eb0672387470b835b032a0cdc05c82e7083210545ca8b9700de033c30a82ad17121a1c129870903a619c410748d18122234476d8b8d0336242419948d1945223445c78ee9063a2c1a4c5c98b06360c84531498b93a20c744c54ee994c2242615c890491a305ac51485ab0b3e0bf477482b912123bac4684ee98b56167c17e8a291dd2262c5318eeb86423032774c5ab0b3e0bf45148c0d063a0c6c4e84ee7863e25e2048c09114513b967408ec78a56160275dc19f05fd1b2e7638bfc81233aec048423f8b92130c30240918d9602445c78255064608fc5f54ee385860b5a365c091171a0b9c3658c0c9dc33b0461447a998521024618432380e60c8a365cedb0cdb066c19b40919dc20242191c251049e009c0598e148123024418c82550bde16ac2cf85eb0cda0c74191807302d60bf44c58353056e093c5f4432384aa2e2419180750d9519b6048831904aa1ea4336816b17120c8c365c1d304a10c8e12a85e9171201d4128824f002a00ac0ee81e3014602dc140829705460f5c5c28b8717162e745ca826100ae083c0378409166619d404586e507b218f436583c906be2e441f88b97019e026c1918b0681232e340488ee186422c1a048c31901212d461ab81678322059a048c16b04aa16ac2cf82fd012119b62d5859f05fa274211fc23f0cda3aec12a8b211dc22d445a14ee184ba09645e0822d17fd19b675d8b8f0cda2ea476fc1911c5d19b60b58b75018a04d4336416b833205aa336cedd00a6095403186230e2a19b47148bd51dbe2d0c12e8259178208845ff4edf80e617a40b381690142004c0434edd80662d7a75dcebb17193b6e1548ed985361862763c19b02d616ac2cf82ab0c320aa419b8ec705fd3b5e163832106153b561548ed3882a161a38dc71d0e363832765cb890aca2e5226ec4dd16210dc620d8586812b0aac2f785eb0c320aa404a832f066e06541ad40959c66384c1558619055238742d5859f05ce0bfc0cf8333067205ac2908ecf1d123b2c05d80950182033c76985870156106420a841b06e22f745a48b97189a311c61f8e290086022c1b0849d0cea0f6437286cb078d3b4e59d8bf300e23b4620a80b89d9f0a0c1428bcc9d9705ac15686870e1219c474485211d960854766c52b0b053b2e7448b870b0e0fec20d8e2503122f7a709c2ab0c320aa42f785eb1c260d6c0ca83371d8f08742c14e13865e08747094ec588162f625a8c0d11d352cbe7628b51165e05b45994b5182e605bc5a84ec596a62e0c0b88b349d7302d42c34eb785863b1275aceb916ca05f45b34e518136394433c4e479c8e3adc59d4ead826a018a753c5e907a63b041ec8e7b806201fa73bc7090ce1391e13082591771189e384862696ef15945ed474780aa026c37a81148c33023c6118bfd0e8e3a9c30c8bdb17b210345b580551d5a0a242d5859f05fe39dc19781951d620ce41508eb5179a01b4308c09b0c6a184434182b28c331d1c6118bfd011e17a42d5859f05fe39dc1978eb1015202dc1508ec707ae00a41b38e470c322de41cb8b768c33148419c805705122fa46098b8d03b2103429a8185042239ec3388b410c3238e431c8c1b1d93033c04d4ec79d4e305a762c2d71c020c2a34fc71d0d3d310e298853518853b0e05a83369d8317a403b83d3168a0fa461f4ebf881a2f62718c0cb018e2c4a33bc25b048918560ec8057048a19dc33c86110c2a1a0c3378e3105593af670485de9d77066c7174eb982fe06145c146858cf21a141574ea78e8e2dcc04787471cee3ac4150859f032a308c2f485a917d215947178b8d1d4e373460e849d1d5711bc2318ab09d4f308c04787471cee3ac41508be90aca3aac204806f17fa0a2460d80cf1d4d3ade12b8b369d6b06147178b869c17382c2ef4eb3819639f2758c5ab0b3e065417f83368e8f023c6118747182614d45e94eaf97b614d461e4e699cd20202316c7170c593ab606780c117ba38e459c4eab811e2f4a753c1d900ae17a45708a291d4e055c308809b0d0618e41598619067219c419782e71c513aa629a8b929d4f18d433b809b02ae0922752c06d00ae076474082450cde3a8e38b86788d171a2c3384e8d976e01247464e9180ae3a02746c0d7010d1d1e5fe8e9104b61d1c748806d011e3a242cf85a70a86067c0b58c2317fa0a247518b8703b23a04336866f0c2218543418679048a15945ca8e39172e033c7464ea3811e167c2d385431d311d1e72d8e91011e167c2d38543033e) (ReplayFast.packedGroup 6 0x1dfe2328c268ea30ce410982e7065e2f5418d831f000a2e1c43e826d82da2d52109c135018a00140bd805300062e1c0358eef0c8a192c38a86f70c4618ec109809b04da2edc35ec03500c509b606280a1014e014c031802f00622ce41388087179e09b4767462980622f0a109cec517be068c5ea833b1d7e2f3a001c135018a00140bd877f00062e2c1098b8504ca1d445c44213826a0314002817b016a02cc02981d513aa18a414986e5173a19d4109400382f61dfc35e8135018a014c77786450e2a188c0018b3d0062018a3bfc135018a0a144ea400380a604d40bd8eef0c961bdc33986450e2a188c06280b501661dfc4ea80630526000c01a8b4f0427084c6ebc52b0b152f0e0b7807c969f2fe41328bca8eff04d40bd80c50ea30a2c4ea46bd80a604d40bd86bd1dde191438a86230c961bdc3398135018a05ec05a80b300a62754031828505160a4c00180351e02084c134852b0b162fe235ec135018a00140bd80b313aa0a141458b8b04d22e22002c0b3014e17a40ce80050d7a2f0c5ef46bd8ea206440ce816b016a02cc7798eb30efe2d3c35e477f8bda167c2f585a900da01a40378ba316762fc45f78e3908ce11d427c8bf309d21dfa35ecef30d7a1d440c8819b02f6014c6eb8beb1746031409a8e71013618e47258709000239d2738cef3016a02cc14a858717f1392e3a881911de62e8c09a80c51c95375e3a8819102d639c477a86bd0ea2066c0bd80531e0e000476e810d051a375a783cef50d7a1d440bd80a700a617a47834ef5817a3bd2784c28d05062ffa725c0531c953bd60a88091032202d405980c501922ec459a8e391e162eba759cef30d7a1d440c8819d033605ec0298c2d17662fd4062806d051a3acc04d86390e1219247874eb3833a02d40598c41081a3ab62c38c528d7b067435e8c1c9c47159462446bd800a02cc05385e90d7a2f0e5e18f0917992f0e0028bc31d8a1d440c88ba1026a066c5ea8ef502f6014c036828d1c452f0e0198b548d7b02d405986bd169f103c2c38e1e8d7b1d440c8819b00a62d3c35e87150c462f0c01a8eb31d5a2ea2759cbc3006a2d3c35e87150c463bcc3a8819100a63acc5d18ead818a3ab2759cb4f0d821c2431c819102f601b47594f0b8aca3c6a5e1cb4f0d821c2431c8ef30322066c0bd8be9178601b47598bc097870b9c05980ad03b6087c1128bc29d67014c1468ba7018a026a732c33b05652f0e05a80b30b4e167c2c3853c969f2d3c7328bc3044a30841d38c12978702d405380610bd22f1c1eb8367178539963a8805303360b9c5a78e611de639945f44e61816a02cc05680a70bd230a41eb8c2700560d742338e61043d39960368751032205ec1468e65174d2d3e779815101222d3c2b28be8969f0b9c3a88053169e3acc295873f18253ace05a80b3015a087c2c581db17952d3e0378ef30ea206440cd817b016a02cc759858b00de3bcc029852b0e7e309c5d68b4f17dd3ace6188bb517f22d3e1468e648ea305ac5b94005832206740cd816b02f602cc0298b4f000a2d9c5ba8b7f018a0a4478587511e1a026c31c87090ce202cc0538e29041e3a0c5b6475182d6066c0028b75052206445b380c5169e16ac2cf820d0606054404880530bde17ac1ab8b6f06761d4470b4005832201840028eb3018a38c45d24eb3969e06440b5817b1e320a444ea8e719d6604d45a94e3f8166029c714820f1d062e8a4eac0530c521b9433a820f000e000c71f4005969e06440ce817b0166029c0298f19052227540028bb3026a18a437286751c52083c7418bf48c53014c314864d1ce1275678c8291169e06440bd80b300a6031405e8b3504d22d4c5d1813101ce38a4720810c800b3c641488b4f02f602d4059805313aa1bdc31d8673041e0854002852b0136162c78ac40f1c3d275678c8b4f02d6066c2d5859f041a0c0c78a8f1d13a91a2e34582149e3b064405a80b30bfe3c6e2c38bb49e332d3c0cd819102f6029c02985e91dba2ea406281351e0f018c31187150c8a3c1a78bc5e913760c744b84f158c963c3a789c09b064e18ec37b86ac9e232e8c1328b9e9e1f05ec05380530bd204d4783c10d01ca05a25a7cf0702a202440c8819b02d6014c2f785eb16ce2dd40628291169e0d5c781833b1c2e1d6419087789c2f05ac0c88b6703362dd419d819d16fe3c2c0bd80b31c4a09541918b6d0482385c4f54e4b9c9618d25a7c16b033a2dfc785819b16ea0a440c88b67018a05ec02980b31e1a026c31a87150c462d3c019813b00c53c36036806916da09a45984f0b88162de2783c1910336014c1758edd1752031409a80630c461c543228f069e13094c01381689e0f066c0c88ba9026a0674616817b00a62d7c073810f08ce309a782c40701353c0e5ff82eb16dd194e5cd86529e032eec5f280751ca93bfe77f8b9c84cb07741324eff860a2fe277ec1dd04f53bee14b8bcc84d301c4134824e9d7f0fec75f8be31df30a742c34e9d9d3a026a77bc63701353bd60628edf17413bce03a81e2968305bc1388b4084cb01d413282509d6704c47594ef18c4e18ba777c0eb02193bb614d833294c7298c04d4eeb863a0cfa774c71f0d431c643504ee780a603140bf81b1021a2e6c331467d8dee19f2759c13b16cd391633f86338dca18ca138c07101aa09c47224e638da21ad20f1c1e3053e))) (q (ReplayFast.packedGroup 6 0x2942308c40f02f6014c035809b0c721c2433886350e2a1a0c2f585ef033e064c1ab820f05ce25fc2ff86290c222ebc24e821292ff02cc0538beb17fe093c12a82ae8c5317fc308833b0c52084a308c06b081e17a452886110c53127460144cf8bd617bc001819f03260d5c207800502f62e1c5c78b83171617fc19d87790c210696001819f0326049c207800502f601b40d28b87171e2e0c5c5833b0c21049e2078327000a02d405385e9024e02445c384cf1d960f5c5c9836707362e42267c00502f602cc053805304a609a40e98b3300d23aa410a4127881e0c9c0018193033e05ec05980ad014e014c035809b0c6a18e431d87150e121bdc31186710dc6069436284cf17422ea45d78ba31e2217fc24e82530d7a13440138e3f025a11741738126899f103c193817b00a601ac04d81a50d8a18ec37b86e30c6a1c543158003033e02cc053897f0bfe133c24e8bf1049e09a412a8629168d25fe03580b3014e2fac127826904aa18a45a144cf82f6139c267477f8bd22fac5f885ff093a2b7a362c0b50166029c2f483d700560d9c129864597da0e6c5f741a5881e0c9c0bd805300d6026c31c87090ce218dc38b86c70cf218d438a862b0006064c0cf80b5014e17a42d3859f034a0f4c1eb854307b219141b3841f1c721b144bf877f168a05bc753497f80d62f5c59c803702de01fa3bfc0530e3314d474046c5975a1aae1cd8baa8c8b000c0c9864517620e845d64645805e000c0c985eb0bda13e405380b5033e103c0bd805300d6026c31b87170cf21b1c31d86f70d5a069431a87150c5619142ff8305064a289c50e81ad09d23a9c29a8bdc8c8b30ac265c3a1184d0696035840f07962f544e88c29093a15940d243cb8bfe0c142ae8a2a86c7159450843278006064c0cf802f000a02cc2f480c5018e02f40648b8317522ecc5da8ba5166a2ec41348e3917462ebc1828565093a284210ace350421000e0018b72834b09142b983ca805f000c0d08b72800716ac2cf810900062f4c017836306320bac1818719042a132c05e877f0632042400281a5183a03ac17582910166029c0298645060a0c9c10781d303aa094c7808bb904e22cea193c17b0bd219d433886e50e1219343558115064e130c26281b1037e26ca265c2eb0e3203ac035829102f6014c4bf8c1d0d8a075410786750ce21b94384863d0c9a1aac04d811509960c9a4bfc17b05d60a4438c806b016a02cc02981971c7e19d4372863d01363c6c325c40d175908560018bd3005e0d8c17581090b56167c18c83030e32014c06386310c961dfc10a8c528eff0bac4ea8718842b01ac148877f17ea0c144bf821512f11dfe0bd80b50166029c2f48253049e00ac12a83d71c4a1024624464b80a60a4417580c70c621c64035800502f602cc053864b0c8a1dfc2ff840f1e251dfe7108eff04aa093a38cc291000a05ec05a80b3014e1d4430a86710e121aac19385ff0b0e2e72362c0b30c8a0c147808be904ca2efa322c5e90c8a25c21b1c363181918ce2b28bea8c230a4c02980c70c2118c605a80b30b0d0d8e059810900063ac45d3433d84a62e8a176c5750c3100be0018109000a02cc31882e9005e2e3c7588b8285d3065c0d18ba8805f02cc08480030c6218cc19c8bd3016a1dfc5aa89d100d605ec05a80b300a600bc61580c90802026c31c87090ce20cf4108402f96820bb417489d101d6014c1b182110cea1b9436287191852101c0174719816a029c2f483d7184e0d74233840b07250d8e05a80b3067b14ac2c58c310a6a309a017c06b02f6014c31e861d0136031c017833d001a1acc1b183650e031c643808592968327440bd80531786083c33a86e516812f0e05a80b316ab0a4c709477f97a6000c08480b501663ac419782e70c960a4c78d464b80a604240bd80610c9518ce6168eb1176518c65e980030212001402985ab0b3e0c6414882eb06063c5c48486310ea201ac4ea8633180e031c10a877f12fd08560bd80b501662d5410a86750dca18f404d85791d592d5605a80b3178518ce175829102f602d405980530c6625fc5aa86e50cea08545e1c52b0aee162c6294b5580a62d0632681391ddd18ce03582910166029c029830502aa2fd4129824f04d2074c12a8b4b041e02f4018807d0c6619d24eac2eb052204240bd805300c2065c325c8d11dde192c37b86731c7d1d465cc8197170518c61758f170212167c2d484bd0ea20c74318475188c612f4084859f0b521d423bfc15510d91d4623789b08c8b12f4084859f0b5225fc318c4c508de25ba109c5e91e2e0c6c18f8a16836317a44c28a510642277a001c2130ea22f4c2f5800305ce0cbc2f781a706b6068c09a80c5000a05ec0298b8d183a03ac0d88bbf0d7a188c38a864508c6043a0d8c005171a01ac09a80c502f602d4053805304ca2d045f481b11c920a2c332809b0dee1004203840b0c623a9c60b46bd80a61af23a8c77f02f61d445aa8135018a0a444ea4b558ea200141098135170e03ac1368ee68ea32d545e942138672084c173832f0ea22d56175877e805f0284053802f006200dc5a18b551849274605980a703a607644e8477f876e30ac3bf8b5f876230923bfc005171e03ac0358135018a05ec05a80a100a61dfc08786450e2a18ac32f8b5f0366139421683d907e239ec5a14b5f82da2d7a5aac3f10111) (q (ReplayFast.packedGroup 6 0x192e182849d02aa055c035800300a617a4205811506c6107c070841502b22fc45e1807707a602f401880b907b201fc1408e9c86c7127400185ed0bd2001403b841907a60f5c1b383f901a60e8405c82a317e50456205849d00d6014c2f48115083e10540ac8bf117462f0c03b83d3018a00c41ec8ea103770a042c34159882a04e61518586822b12742f685e9000a01dc20c83d307ae00ac1b383f900f20e845e182a304a500161d08c46800702cc05a8005022a02f4064800316662e5c71c85870c95000e08a80c9017a02d405985e9177206540cb81591d8204e42c38003037630b46248c53060a0d8a0ddc0030272045405e80c9016a05647608bb9032a17a433b8a11142e06ec2ff8b40837704e42f48677016602d42c38bb903262e040dd8463140519de00180b3016a045406481590b0e04e405e8ec11772065c0ca81930bd2167c2d4830516ea30c461485651d55000e05980b50006161c09c8bb9032e06540c98ef30bd22fac5b68bf517f217fc0dd8b55156906ee5dc81970326167c2d4846e8273045405e80c9016a05647608bb9032e06540c980031de602cc2cf85a9184e2fbc61083050b0e311409c8c490bfe11bc2318a08827305645dc8197016602d40018115017a03242c38c451de62fbc0ca8c27060a064c61085ab0b3e159409c87f50376262c4f241599772065c0ca8193022a032405e80031de617a42cf85a908ea18c45da8c3915620c145088a03142e30ec2b285ff0cee05645bf4c3b98a6119c5c04ab18b52167c23a85e9185a2dd46188c2b1686119c71c8b41156130e62d4859f08ea17a45f58b6d17ea2fe423385ff15692ed631885a91772065c2cf819308ea065408a80c9017a031c0018ef317863084314830502b219dc24e8bb5180d05666128159169638e46264c25969a38e46284677989631242ff8676976b000c7798115017a03245dc8197178606543148305032630840758631012600142908361093a314c2b28bb504422f22314cc2d18562d0c24e862898432e2c5988e3916f92f0e5fa8b3b17e6127471c8bf0977304540628ba6976b014c01a81d71cb609225d5cb81186203ac1828160972331145d6897f080605bc76042479de62fa208ac1151825002e2b2800b048d2e2e5bf849d16f52d8e38486169683159461449d187360d9c61246ad9de60e845f946ab87b20f4a08ac003022a0e9c1148c208cef16a425e859f08ea17a450b8a09093a119c5bd464b80063bcc002861181223b2c5ce44cf8aca0f32192c39b17d90ba61eb8bf0848f091c2b983c880170a341828009001605841e28248822b04545fe415988ce17fc5044115816a02cc2c38159000a000c779852102f6014c047833d05d204540018ef3011e056400285ef0bd6308c325832517062e8c1ab830513d627942b284ce864b065c61183250bfe3072192c00500063bcc290808f067a05ec029809b0c761bdc3568115064a064c6118be9000a000c779852102f60c1404882411cd904560018ef3011e0cf40ac80050a4205ec05a80a700a617a433b8115173a2ed477f8193032e2e0462980eb1c3e026c31b87170ca218440b0411580a600140018159011e3bcc19e867713a2157408a44cf816a029c2f485ff099e065c5d783d7175a0d9c35544cf816a029c2f484ce8c97192c2078b40822b14840bd859f0b522e8c5c48e730326065c04d8b6d17ea18e407585ff0e1219245f7846708ea045418d8a0893a314840bd809112120b9c4e88ba31ce6064c0cb8b6d17ea03ac3a38b5588ce2fba4e8c17b060a28ac2ff89d10cf21c5c31b809b0c962d0620681971881274612d82468cef3bcc290817b05d30ba45d48b8f18622fac6168193005e2dd404d80eb0c6e1c5c33c86c713a2159424e83cd001619da4e8c17b005e026c31c87090d8239841738c271097119c3a341598bd617bc0d38003016a02cc2c3808f06ae3bcc00285e9109627445338a4f13ce29841208bf917122fac2ff815902aa0c845fa81a116da275609a8ee693a30cec606484b80063bcc05a80b30b0e023c19e85eb0bde069c1ab800502f6014c4ea833b13a22e3c03c816f04f6212a4eac5211c4a299c4f38a610af23bfc61849d1816a0cec61889d1080610242068ee093a300140018ef30a4205ec0298e7c936704d4777497f9d2e31142028c4a8d8b18d404d46299c7230a219ecf09050e2faa001c0b50166161c001432783b208520afc0b3014e074c0ec833c805f102c61340038006067c0178127824e0a4c14a8bd4824f2f8c1488c30805f0c9c0018193033e00bc002817b0166029c0298127173a2ed46188c531c3e01ac04d86350e2a188c0af8bf904a607745e581410d79057e0028b9d00d605ec0298e1f013618dc38b8651016a029c2f4830516c6057c308c49d18960f5c6228367034b0e6c61d4127864e000c0cf802f000a049c5ef8c2d173206945fa83051cf206945fa81d9000a2e64035817b016a029c02985e9013618dc38b867904921594267cc4907ae31041b3839b187106960028b9900d605ec05a80b3014e014c2f482530056074c1eb8c490812085429a8c40824f0c9c0018193033e17bc2f485eb024e0d5c0d284cf0d8a18445d08bd517b62f3c2ff86288c2318442f585ef033e064c1ab80b3014e17a40e981d513a2094c78085ff17462fc4314c33b093a) (ReplayFast.packedGroup 6 0xd8c59b8bd886c7014c1c9839b0a6a2f5a192c01913a225fc1928ef31d3d0c9655a8295030e00645a08325074a061c0358bd9052a014c04d8363015e2cde03a86390e1219c431a87150d06188c14a800300a63004355825504a2009c0e981dd041e2f1417382eb0d7a2de409681228d570a54157436380ea093c12a86350e2a1a0c14a82af18010c9603a806b00a6026c14b826504d2093c129825503a60c9461e86370e2e184c31a87150c5601ac0298bc5168a00d41b1432580d6014c04d86370e2e184c31a87150c562cdc01a86ab17b62ce41b083248d57014c3554b378c6e1c5c30986350e2a18ac0358053178e2cdc1b08031064b0c9403e4b41852a01ac0c38053013618e438486c117e22f345f7800300a617a41b0853507260e8422e8bf30826138a55ac01913a20e946224ab18c721c2433886350e2a188c5fc807503c62f8c18c81270006014c5a7829703aa1af4129820f025a007401382e705d6048c5c049d188362744513c2a70b0d274638c89d513a228165028c3d17de0ff40ac8c3e940b10141ff8bf102b2311a4eac28705222f3a4e8c41b030e01ac029809b0c721c2433883a517de27441518dd693a3014c5ec8bef00ea0a8c742400597e20564002471988363be2356c0eb05d61d1a355c535042918a651785771451132e2978a22884b2f7c62985a70b3e31042a183bf8a6a288a134c29704d1006600c8c1c86c715fc03e83bf064b054c00640198032000c1b18325084a132c35580c5017a032431482a50e32023a355c32500320d8c21284cb18460a3c03b8f15031201ac02985e9013618d438a862b0d5a023c5ff8c27074230ac35586288c97096432546ad86c61094001829907961b3c60d44cb831201ac18284cb05322ad426582990d59132e02f80770006132c05d80c7017a032405c8c25082217fc60289d10192000c03b805f017602e42088c3f018e30142978229189d27462d3859f144e08a429e44cb89961ab65588f15051a014c04d86350e2a18ac6228c09074201dc2f48c2518a21aae12c84110c971aac2bf44cb9562000c1e58c4507423142212c01906c60c94265842500ee17a405b83d706ce3b645af44cb86c6000c265864b018a031c05e80c90c521ab438cc3cb1c9e2ec2325c3250032132c32589d11e2a01ac0c48c23051e014c04d86390e1219c438c861917a9274630c8c268c97006478a806b03120c942658c23051e014c04d86390e1219c41b180030796192c367c3a11825192e3258c3e879701dc2f483ca8c970a3c001805317ba30ac0ec8535066e0b9c10b44cb80320c94212c3051562308a1e5c41101c6132c1eb432586c6006478a818900d6000c2cf85a9064a308c1e58ef317de2fac15283370666023c5a082e705ea0ce47278b6d08ea2e8c075846713aa1d1c0aa8a050af628221e5c32506c601dc2f48be9079602dc15083d713a2309a1e5cbe90032308c1b18b4107960a4c5e943cb8bd201dc129802b07aa0f641eb84110b3e169c2a18f15031201ac029809b0c6a1c54367864b09823a642128bdd0a6a30fa192c325016e0f2a55ac0c701921ab63fa8e3918090f2e00c85e906c601dc1eb8367156a06960d28c44864b0d8c2f48b4107963bcc5f786ad079e0c925a0c077000602ec06380bd01922f0c129801d01721044602826916910f2e00c8319024e0d8c78a818900d6014c04d86350e2a18ac1e58ab58bfe192e4638155145d15fe0188080879701dc03585e917f2093c1298255005607741ea8bcb07b2394c01a808116990d8e24e8363168212741e58bf100320c9a1e5c0191e2a01ac0c483630502014c24e82971806031c2bf436380321274625864b17e20a3c78a818900d6014c1b1809b018a031c5d78c031c9e0f2c614436380321274625864b17e20a3c0c4800300a618e438486490ce20c9c614833705ce0d8c5ed8ab5011d1be662585a70b3e1be2325c019093a312c78a818900d6192c06380bd180609a45a34b419db630a237cc5431d5e289a2bfc09b0c7a1b9437c8c4b05420a5c6148c030bfe15fc2b68e7c956b0bd47278b8b13662eba558c5ff145d192e029807503c6094c5ed81d305263abc10a436380a638a2193c3cb189500be02982e8803330740178ab105460a9c14e8281016e02a424e8189003201ac2f4836307a638e41f386450fea014c2c0852b0c960c9c5ec464b80a6102c74a864a8feb031c05e8b3c8c97014c338839b1d022f5a1b1c2a3054e0a7414080b700a62fc46018bdb018e0c9e0ec85810a5608542638a2e805f2ac41538281016e02a424e818900d617a4017836307ae0d9c7638327187e0e6c61b4327831201ac02980c908020e841938bd886c7014c6238bdb019210040ec82e99d8e085208ac07504a60074174402f893a17a4017811500ee106400f83d685d317bc03a824f04a602e40ee87f4822b1274017867717de0d8c08a402f800a30f200ccc1d02aa055c035805300320ba420f8ab105020a7415482a30c522fac0178bff017a00c412c8e9d00f9132e00f80b885d300642f685e905d201dc20c83d307ae0d9c1fc807915620aa4265862885d3127460b4019893a17a4182864b003a006400f80af0162094c1744ab1893a305c20c858693170aa42c3464b893a0c143258bef0cee30f23fac0d704fd19de03a82a304a600ac2f4841907ad)))) (q (q (ReplayFast.packedGroup 6 0x9c414c863307f60ffc3228587064919161ff83fb05321014205840107963be44bf44018bd23134623864509bd0ffe1fd85e907fe0ff420084df0c8a30f2319c2710532000c3678633030e2e447278b5509dd18ce367827105323bcc02f800b00d6000c02985e9074a18cc7278333066e0ce417382f50f0e161c61189f5051e026c31c87090c9226cc07183cb017201c43c485650e6e2ebc0b78b4693eb000c5f98ba316da038c09a80eb01723b9c038816f16751e1e035805317de2ee4147809b0c721c2432487869367014c5d889b316f918ce1d286cf04e20a64779805f0016000c4e885870c6627d456787928c6730ac61180e3079618cc05c4acf8bd22b3a3c9c5e917f22fac5f985ff01c61e4c05c49d193a22fbc5dc8c2718822f0e2f483050bfe285a5dccc45175b105461f4acf860a285c3af85ff0172038c6284ab18836105462646338c6630a24facef30016000c2f48c4109be31143228bef060a28442b28c3c8f0f2de44d98bac899f0d8426747298bd2285c50584c314051ab61828a1289df061c0c48c2c84e3000c13884ef07f61ab477c829b1846103461f83cb12fd1ab61fd841f07fe2f1c20044ef84e20a6c0018e1d001617a435684ef0e522f7407183cb1df202e45ed8c2300ea1e242b28bcc8e53304c27786ad04e20a6c0018e1d001617a42d3859f1df2308c2a1853518361e1c07180b889df1ab413880031c9e002c2f685e90bd6107c5e384f909de2e845ef84e915a113be72784ef05361ca42c38c228d5b1ab460947298f1e107c001829b066e0b9c72785ed0bd613e43948c1c8f1f393c5d3472980d6014c149800b0bd213a456a8acf0aee1a2a356c2711c9e1ab40be8ba68d5b27d46118bd3000609c414d833705ce01ac02982930a6a1a2e345809a89df06240be8bb289a30a2c714427184e2002c2778ef909a2309a319c5e900ea18cc3c444d198462f542f485a70b3e1342277c3b704e230ac5ea800b0bd2169c2cf8415184e150c3568c2284e30edc13883fb1df20c9e1d283258bd225fc61f83cf076230d2138c327076e0c940c3806b00a6000c77c812701360e9431a87150cbe188c2f484df09ca30fc6e68bad028206cc35e816f178a09c45a24325801617a42d3859f0826106c19289d117ba13462a186ac864f0edc00580030bd20c9c77c84d117be2f745f185ff01c6285c3c7879301720c1477d44d1830e01ac02983271df2049c04d8127001617a42d3859f0a8613bc26886ad8a6a2b72268c6370e2e19e4005806b0bd22ac418281d90d5a2842193c3b713ea049c394818700d6014c04d863b0dee1b8c00585a70b3e150c1938bdf17c611842684327830e01ac029809b0c721c2433880b70156002c2f483270a6a283c56f8305064217fc5fa8e83042d0c9e0c3806b00a6026c00585e918a631445588411064e0c142b08a1093eb0edc20a83a5187d234638b86c68e5701d414b80b887a701dc1e9440188023102268c5ff09a11ca600584ef8bd2310462283718bfe2b92176cbcd04d22ce2030cb4304d22faa00cc5ab0b3e0bec0944009830e002c035800906c20584182800480170064176800b17860a941b8808e80170bb45dc85e90032000c4fa84df0016018414c8b5517860cdc17a84ef01c623440a688430e56055439442ed97962f0c1768bc317720e942f48019000627d4271800b0b56167c5aa8bc70536038c19b8e1d05fe02e408e8071175a2d140a0816f0e512f2e4fa8c2313162f0a5dcc41f0032000c4fa8bb9178618645e3c5e909be17b42f58e4f09f52f0e1d2800b184d1bd604d86f5021d2ee600589f5074a262c6134bb58bd230ac6e68ba8972305440be8eb517522d7e17a833696ab17a46e68e4f18552d362f483d780ee0f5a5a0ce1d017127d6609801908260e8460d49ef8aca28a2314c629144901e62f6807907ba0fd44f889f50aee27ba005c0190bd2002c06280c9074a30fc6e68bac966f0bac55ac56512f127462098c3e9087017c14c80b88d8317a45d28dcd180906962f481531b9a2e8c1348b3482a72d241348bf2806f2fe41348b4c80170694182800b006e0e9403b85e90032105c1eb8367186a08f42f781531df230041d68ec1187e01e412c8dcd04f62eb40b788428d5b15b412141538bd2105c6228403187e37345c88878806f17a400c80030016105c26f807707ae0d9c1e983d9034a0a340c3806b00a6026c31a87150c560e9461a803702a62f643228c01075a3b0412c80808c8b01dc2f483d706ce007c1e98299079602e406a81d082a7002c03b85e90032105c1eb836706ba0694146806b030e014c04d86350e2a0e9461a80370c6e1c5c309862b03b200340a983b71d4d002e1d28c3d034a002c18283c31451002e0d2828d030e01ac029809b0c6e1c5c32886790d8e0e94322800b187919161d280190c8a311451380190c8a0694146806b030e2f640ec802f18891aae0c3806b0d59191620d8c4480170c14146818700d6002a1b1c41b144d0c96209841b18a106960c3801900d617a41928077082e0f4c1eb83d900560d9c1b186450cee094c128829704aa06946228c01186a100c01b8ec11cd21aaa0d2c40d0349191603b85e9082e0f5c1b3864486c717a4001841709c6117403b83d706ce0d7400f802b0632014c74f81e30cee094c0938297013618e438486c1034a) (q (ReplayFast.packedGroup 6 0xc962a085828033050c02e80188493127420d800b000617b42f485eb16422c9c182842309ea282a003c49d08360fec05580df001617b42f586c70492050c0038c2b184e0d841e383d907ba2d0c021808b057213d40e74007883619e4328849d0bd20c14003856d1421092633c8003162e2c840ec83050ac209220d2c00b02a60c945cb8b83019a069477c43259df2002c5f4815308360694192833d064e2ecc0668ab0867b311c0668bae864f0c142f585ed09f2167c2d4849d08d61ca2192cc2b019a2ea214cc00316260334593427197f2169c2cf8bef0a86063c3bf415382a60a341458bd482a7054c5f541a59d12106c1fd800b0a42026c0d2827105322e341fd8e89013618e438486710836000c1928b2117aa309c1188e810a6630ba192c2e701ca305c159c49d18390a661fd8e89013618e4384867101560a7414c8615170d0a661fd8e89013618e43848671083616ac2cf82fb1c522f545ed8bdf093a0392003c243000e07640b08bdb093a2f7a138c5eb0bde0d520d2c63b0dee1b8c1fd8bf117122fbc5f98bf5174612742748461099900160d28b808007000c0028b8c84272e242b0809083c73c2419e8be4834b15945b64003800638ba0c7cbf90a6a2f320acc5ff05d627320a9c291179902ee175884a8017105477c40098316063c5bf816b1731001600180050176031c064800900161fd460280710c320aa420a8b408017002400280c50f1d002600280c9018e0314005800902b2054c3608325180d054e0ac80030016001406380bd019200240a985e90b4e167c0d282990796078c6118c29184e15941148c2f0a7a14bc56d41e38006002c00280c7017a03240048153034a0a641e58159017617a41828a110ebe210c20981e31786388a0f1c00b001206942f485970b4e167c2f582210452148c62a853d0bc228345078547142906960ac80030016001406380bd019200240a985e9034a2d0c6118e390c6506ee5ea8c230bd2169c2cf8543184e14d456d41a58016056418280090bd2285c50885a70b3e150c5078577184505660058005018e032400480c50bd205643608bff06e230220acc0030016001406380bd019200240a980c50b4e167c01b81a502b2017c779829917ea0f2c3c989d104522fdc29e852f0efd056600280bd001200dc00580090b4e167c1ff41538bd2169c2cf8c05185631440a983051786284450b8c4d0aca15dc6238a0f082e10042a14009800a031c00585ef0bd606ec20a8ef917fe00240ac41399cba1afa004c0030376105477c80050192031c0048bff060a002c2f480bb0fea01c43ae80b9054e04e20ddc0050192306a002c271037618640dd800507f6262a0ddc00503761b3c19341bb800a06ec15383fb0b0d06ee1d28c27001609c40d8c5ef0bd604e40acc35301c904e62d5859f05f504560e384f681cb084c0d8402f87f604e2004cc0517ca0a8c08a400584e2001430c800505521b3c001833713660024141802f1da60b9c0358bdd05ea289c5be8bad156203ac0c2884a805f26cc004828300060014154833705ce1b3c03580531c5219d4372863d013606245588586801326cc367800505523b54001833705ce0ccc19c805317e601d40f18e3304a62f7412a81d3050a37aa002c00b01ca1ab4072802f0d9e00240358053136609c40028ef3067a026c31b87170d8e18d438a862b001617a40ac8c2b1846133c61480771c7210443258b4282b3039400583050bd2284a072c247000900be367800900d6014c4d98271000a3bcc19e809b0c6e1c5c32882a7005e039461584150b1614ec61383a7185d039615386cf001601ac182816101d23b4c5b0402f854e3bcc5f984150b1614ec5f783a717ed00163678009136601ac0298005024e026c31a86370c721c5438b87090c461a0c32886790ce20e940178c2700161b3c11e89d1024e002403585e9060a28440b080070486096476080e516ee2f8a072c6cf001201ac005830502c2000407285e90eba285c00180531c523a0403182e702b204b40918baa805f0e9461383a517b20e94367800900d6014c0028127013618d438a86831366002c2f48e9f005e311457281598bd215dc1598a10805f01d404d86350e2a1a0c345821505ce074c109825104aa0ab2002c6cf001209c40358005175a05647848787005e1cdc5ea402f80d6014c04d86370e2e19e432886cf175a26cc00585e9060a1d7c0b080070486095412c8257005e06ea3c3c6cf001201ac13881591e1200145d6873717b905663678009000a2eb409c8bee8013061c0be8bb509dd0016002800904e23c244d9800b00d6014c2f4809b0c6e1c5c328867902b22f54182875f02c2001c121825504b2095c0ddce8d1671056631c87090ce210540298ee4801309c4367800b0bde17a42d5859f0bd630ac18282fb06a6084c4ef4005801601ac02985e90f0e10540ac81bb17d6061c04d863707361c5c5f686510d8e0f3c0048587000a028c1e389f587b210ba3c3c9b30d9e2f745f98c2b052201d41518253049e061c0e982550f0d26ce13883a518011e2618282eb12e11ab62f486ad184d0ace18e82b28f0f01ac029809b0c721c24338800b1c4a083c173821286e30dc4603473783b200ba1ffc54307fd19162ff853515bd18ce614856515c10ffe2f48ae515c215dc56e432597fe2f0c60442718006) (ReplayFast.packedGroup 6 0x13e400185e909ba2ca45938b1309d2282a002cc0d0b3e001c05a8ef90b4e150c2d5800517b6312c7578079016a3be46258eaf0b3e169c2a185e9034231242ff86f915be055445f4005800e02d477c81270b3e169c2a1897f1d1201ac0bd80b3014e16ac04083030012065c05d8005047a0994134824f04a609540e98019006e2f645b58ba105da2edc1b080eb02de00ec05f800d067a01f201bc2eb16f22d9c5988535017e085200cc003003200dc5ec8b170a5e08c45f04037803200dc1188c42803317a400c403780062c8c5858b130a6a05bc43240058b3e169c2a1803700c208c40028bd9179a2f841828565099502ee2cf85a70a86000c2f48b2d17c62e04622823105d63154299801992ee26d40aa8864801316ac2cf80810606001c05a8ef90166029c0ad8327001208c400c824e8103167c00385ef0b5617ac0c981a105f60d5415980e480f30c0c5bd82eb139500161758005060a2db2030c10b060a2ad201bc00316320c140c7400984e22fd2003cb8d000e08f401b806104ca2f0401d8bd500ae00243d48c23185201ac0938075052e094c0e98c2706c214d403c8b7501d6061400686130e2e18dc35f809b0e7e030c05f8bb5185901e65ea80091846309c29a859f0b4e150c0018b21000e08f40308c2900ea0a5c1298027003a09a42f685ab03760bec1df812307ea30ac0a183dd165e224a01bc18700d600240038075052e094c00e82690bda16ac2d3859f0a860c9418180bb077e0fd401b8bdb16f6312c75782eb139215ac4cc40378bda09a41fa8075052e093c12a82530b3e169c2a18e8903a608f401b808117a617b41fa82eb16fa2cc45bc83dd00f214d41908a7c810309a411e8081034a0bb40ac8bdc810317a404089b4834b14d461f8b4502b30f744cd8577133d02064e483c1133100de0358b8118a200dc5a78c4501d6020205dc5ab0b3e01ac0c38325060600242d3854301762f6c5bd8c4b1d5e056462440bb800e01d414b8253003a0994134824f04aa00240358187034a167c11883250b560c0c00cc0bb00320e9a05dc59f0b4e150c2f480bb17c62f645ef8be1093a14bc4da40bb8b52167c23a85e9017626d44d68c431876311205dc49d18a6310c05d41a592fe3a240018b25034a0efc19343258b3e00242d3854312fe3a240038075052e094c013801d049e09541348265047a17b42d58371077e0fd419280db01720bec091812b028613545978c2307960bb45ee8ba109d622441ee8c168797304c5d38c1b0a6a13ac45743bf81c6104c05c4371800e01d414b81bb04a50c9e2cf85a70a86000c2f48b17165a2c8c26e8645165100260038075052e094c13485ed0b56167c2d4800b07ea0c9c20d800917322e4c5c78b95170e2e5c59981bb07ba0c0c5b2847505d6119c4c94009800e0c9c20d85ed04d2002c1fa8075052e094c11e85e90b3e16a40048c29185601846168c2703760f7424e8b7508ea119c5364327852e161a004c06b0012002c0038075052e094c134823d0e3228140dd832717b62dec61e8c47168e312414882eb01d6119c0618746864f1c642cf85ab06063a240358269001601d414b825303a6093c12a8265064e03ac1b8849d074f0ae40724371989a31045e48b4b01030d8401d83dd01860204006833d96c618ba193c5ed07ea17a45c58b7d16620f744f68a7306422652192c003034a2c920ddc027003a16ac2cf85a905f611ac09541a580062c5c5938b1516160a4401d83dd0186054e74e8080800f169c2cf8007001218440c38c2917aa2fac61185650a86309c0dd853502ae288a004c153171e1c6400441538e3213ba00cc49d17160bac5ef4007981a167c00c85a70a86054c30885ab000e0c0c18281a517b62dec6258eaf05d625da0d2c153003218442d5859f000e0c0c0d2421390b60c7c43741a5860a063c0d2859f0b4e150c5e9800585d62de45c08005077d06962cf85a70a8625e44bb856517c63114299823118a9063e0018b17161e2cdc596415b834a0c920a9c0190b56167c003830317d62fc45e68b6d05d6042e5fc85a70b3e2fbc2a1818f0177156c4e440198032084c5ca4019800e00642d5859f0606054c2908c0d0b52167c38c84751df2002c18280bb02162e2c0ad8bdb187a3124175846712dd042e2f480e512e2280c19381c30fe6042c5b9415b8b52167c23a8b8b093a2f7c62082eb08ca25ba05dc5a90b3e11d41fd8e890bda17ac27c83271716056c0758bdb187a312419e80ba864f17a44b8872917be0bac5bf415b87f612745c58bdf17662ac407582eb019a25cc04d86370c721c5c38486510c92056c0d5810c864b16ac2cf8303000617a458b8b0f164213743c440198b56167c1818beb17e22f345b682eb16da17a42cf85a90e322fbc23a8bf508ce12744d64007800e00643084249856e02e20d2c305034a159451585ff084906962cf85a70a863114629849d0462069200cc00717d200641188c170b3e169c2a1824917aa308c6218e8684930c144f78c22834b17a41828bc3141e2f8c2998c548033000c2d3859f162e2c845928b2d060a15942a183bf1645001e77c829d0006169c2cf8007162208c4192400788360694001859f0b520924003801916510926001859f0b52006459240079d12106c1fd81a517d2054c290859f0b52001c38b86370136092400cc46b0031))) (q (q (ReplayFast.packedGroup 6 0x305c0048edf0009002660680050016018403781510b56167c0b582fd012217ac2f7835301ca0f0c0048ef30446078c01b81e317fa2e9c0c5805501960cec7358e24806f01bc0b58e1b02b5002600281510b56167c0b582fd012217ac00585ef06a603941e1806f00e602ec06189d5001238bc059817b006e2ff45d38e5501960cec712809b12d618e4120870916ae1924093403782d62d9c5b780cb1c2d00262f585ef06ae05ac05d85ab0b3e0c0c0ac806f02a202444ea80e507860f141e0815b1c5e02cc050800917422e7c175815f1c7e19d4372861d16a6039c0854009831627540b580bb0012063c065833b01023892004c037001206c419d8e471c4906c659e8bbb17ca097401d8152834b00347138674831f02ec5e78b5917763c0c0ea8e43024d056e0b58b6716de2da40c080cb0676389412a825706462db20acc0030bde17ac5908b1b1dbe0a1c1ab806f02d6000c58d8e31161e2c4c02a818b06762c34073812f1c5e06745948407013618d431c87150e12197c32481b7021a043c17384bf01c9049e073812f0219002e001800b044e2c7a091c073033a0efa085c03d0019002e0028edf0015030e0618b7280173034002816b0b56167c181800b01b605ac0a4810b00cf016c033410b80e617a45a840c385d62f4a05dc05500ae2daa005c151012205ac03980030bd22c5c5928b13161e015c148806f03020bac0058b2d0812159458c832304ca09a414b825304aa2c545858027017e00ec0a98e15078206744dd85ff1651002e037805700060a740058b2705320ff404d86390e1219c405d821703a607641298b1881770a747664005971a30340028ef30bde02ec061830500c208ac1118277182e042c1b1859f0b4e14f43148c2282170c142f48bfd183a127446b8257177d030e12380048177001403cc22700c3000c58f4037819602fc59e4005800a2e32003c0471b9500166068c17000e00142d5859f00c2308c17d80370ab6242201bc9e714ce0c844c6402f84c20304712401980ae0842004c0750bde395c1274007800e002460b4007800e0a8c75c40098bde001400380750546093c12981dd04fe0024069801d0172106c00c4009800e0a8c03a824f04aa00144ea818700d600245ed8c03175e015c19d80cb005e3892004c005000e0a8c75c85ef00ea0a8c127825303ba09fc0e9801d04aa27540c3806b000600bc004841b0172034405d8b1a801317ac2f7835713aa061c03585ed0bd2002405d80d10172105427c8e8900f22f745d0803717bd01e6035818713aa01e431c87090ce23b3410840bb80062c5c5898e3100ae0cec7124009800617b42f485eb16362e9460380d1093a02e420a84f9180a13a45258a0b063a2b52003c631182e00140038009036217a46e682b280c317bc2f583528013001c20a800513aa061c03585ef0bd217ac1ab8009179a2f3c5d083050676032c3ab89e513be0f0c24e809b17be18d426f871509ca197c13681b4801317ac2f7800506ae001c20a89d5030e01ac2f4805700c2137c272800901760c140ec80c303622e9c02b84150676032c4f283c305d1030e0028bfc817717a420a84df09ca17ac2f7835713aa2f945d1833b019606c405d89e5078227641f88bef072e2fb205dc18700d605540da86650dee18ec502809a8013015c0c3806b0bde09ec05d830503b22ff400480c3166a096406088d904860f0c72840c3860a0cec597886e8177061c03585e917ca2cec5d1816f01820cec0da8889110619941e18a6280c3001400cc2b3036100262f489df11ae0cec12c8b34800f2f4c002800913aa061c0358057000e006405d8061060a0764061825517fa090c33f86e50c7a306c1fe8ec88187036474d40bb883617a4271845d13aa17bc2f6827b07ea018418280bb180a2d2412c88d911ae0f0446a40bb81760e745a240bb87fa0c1406c805b01860f7435588d504b209745b78bbb02860114033406197e60e745f7401980ae27540c3801900c20c140ec810b189a0ff405d410b8bda167c2f585a9093a11ac27a8728817703640358c07019e02ec04d406182162fd200cc5ef0bda17a413d83f500320c140918061180a313412c849d11ad048e5a5810b893a06c2030c5e907ba23544f68259093a301a00cc5e90b56167c59d8bf517e612741ee89ed14e60c8417d8994800f001400489d50bde17b42f485eb06ae006400380d100ae061c0358061060a076403c80bb8c6e1c5c33c82430103095474d407980f230145d88c4d01963c1203cc3fd0136033c0668ba480c317ac2f684f90bd22f945d18bf517e600de19d849d09d2292a00cc5eb0bde00141ab85ed0bd20fd400385ef04f617b42f485eb09f200dc1828019093a21d44f68a0b13be235c03d81ad166900de2f585ed09f22f9459d8ba317ea2fcc1ee833b09d228ca004c9d5030e01ac0018b17164e2c6458d8057019e0ff418281d9013618dc38b86790486095412c825716162c5403880490012034c0434009860a17b42f485eb0012001e20d84fb09bd00162d5859f0b52001c05380b3014202d40bd8005171e2e545c3806f00ae0a4401b8611173a0994134824f08122e145998255007601840a980bf0ea22e0c25e85ff03260c0c5b2846f05d6118c4d8406187b20f742178b96806f02d477c401996962ecc626816f07ba21c2004c5eb0bda) (ReplayFast.packedGroup 6 0x25c609b84650e5925ae28182b0921316b42d0847089bf01ac26f48d78976196a46ac05b117f0e741db8c7c8d731ae403f458b82e6162a448c8911a1a05c4657489182e605b4652461587e61852444c43d0cd712ec33548838b7e1802438c31d1c191b760c286dc90df21bc6318c5702de3182437c86f18b605c4638486f82e605b462c458b80fe162c083486598fa0e841d68d828e23174c388484b8742364a421c13718dd1fd63fa81350276331a3faccd3026233ca3f9cd930a6a36923d4c31f1c0a0cfc3d3c4250e4919e633c816a8f3702c404f8430842b0a1410a4699830a061c34c4293852600623c9c04301a2019a3c7c2a516bd1e2614480c11d25058624e81608a4f0614075816d025e149a3c3c56b13391dfe53f857312091d7e2b58a7a8ebb038427b47578ad629aa3a8c56b10191b5e36b86a68e8f0174092802101711b5e1ea84a082ef1b5c0bb4745887a17642d9473f8c1a37a239bc1950d5d1ca6166816a8e3b0c7c1a0471b9b1a32141cd8d968e3331dc6a6839b1a9d1c5e6a38d510aca356238ac5cf0e23182c0b4470f80e201d4103827c8e1307e40c747079ac6330412c8d6e8e0b168c6fd46eb8156027403b80710dd51c0e0e1835a864f0f4419346ff99a6332c0b78c988dfb07f413c46fb858203ec16c46f9896e196a37bc32106611bd6038807504f91bce3d3856d0e891bc63cd85690f4d1bbe6fb87208dd710c41fa44e98b8a0b1c16c84e905e11ba62e282c706361a62373c5d11bf51b960b9816d19511a1618986848117012c04546e3823a079e21e847083cb07940f385b28dbb03ac3554307860e1c0236ac04500cd1b4e2b88afa8d9f2be42b8890a8d9b1c6c38546c780ba11ca362c70f09410dc61b886808d8318242fe46bb8aca0f2235cc5210c5d14a601f85288d5f01d415080b88d5b065419a46ab80aa1bd2354c04d00591a8e28485d70b651a7614181d704ae091234bc5d31bf51a2e6f986b48d0b0ae41ad467f8c1617f233ec4b7037519ee2228268871b15540b44385870a005c1c646798b5e084233ac4b3087e09b2338c43f03750c3618e830c8cdb081c0b5466b86fa06ea334c5d905f9199621e81d28cbb0b0418f82f08cb710f413642c985920a6232ac3110361194e1be82108ca31a8c325cdf3012919262ec811d05f91916283802c8c871304251463d85420cca31dc5070a0a00b231cc5b70bf90c3e731834082f3040c0bc424d85860c3a0eec1dd049918de15c83528c6b01ac03481ad02ed18ce21b84a48c570a84336462980e2034c05c43d3809602220e8c3d307ae0d9c0e8452381c2148a093c03900aa02fc31381271cce18aa313c17300f9188e0218088894f0664076815e82c7129c0b1461d888a12c4269824686d7095c1b5461b8a1a16ca30bc0b3038d185613985fc869f0bac07382e91c8204321a6c34f069a17f2309c43d0375184603e857300fd17fe2d081688bcf0b240b54063817a00c403145e5816e10b22f1c4bb0bf90a6e14d81a3077d17860d1859288b3075c122845903d900360d98357001903960cf805d01c9165e1b4838a8b270aa46f0458b88ae18ba27cc0cb02e600e427c458785860c222bfc4bb04d913e612c84f88ac3043c6f2800c8a8f028c05083328a7b00ac1c4453b88aa3932294c44f020d149e087865302b9149615485888a4713c40e645218c4e018a27cc07d1c8a09121b5c28303ae1a14122436986d60da42d944ef832a071a274c6910d19116622c867a8603030401d826109d10be617c85a5060113a60348e6e805f01a4017415380d2054a10ac0570429137e05f8ea089bb0a1c73244d1880e1cfa267c5451925049e0bf8126899701a42bf44af85163a92256c3b71bcd018e0298062841f015c107424580da09120aec06b02b90586035816080fb01a403e43c980de0f221c9c0590725043e02a810e82230154088411380aa044a086c05502190f1e03783c680ff01a403f43cd80de0f32255c7110e0511d638886ee88b71c4434e43238e120c8a22cc7090cd5115e384864288ab1c5436244258d761ae2211c6bb0d51100635d869687ff1aec32e43d58dd21b721e8c6e90da50f2e374865a878b1bf437943c38dfa1bc21d3c6fd0dd50c9638e832486e31abc37d43638d5e1b9a1acc6af0da90d5e37b866485db1c5c17643518e2e19a219ec7070b250c9e3828592864b1bfc2c9400d8c360032191c61700190bb6309800c85d3015c26842e58ba2178a125c07504950b8e2da85e685c316d46ed426b80ea09aa16fc5b51bb90ace0708dd2811701c404542b18b6e148a14cc5bb05c50a5e03b83d084f701dc1ea421f80be087a129c07504a5093603a824c84e301d46e4425180ea0942136c5b908a909a62f484ac849f17a425742478bd212aa094c05d025104ae02e812a811301c4044408780e2021a046c0710119049602e8124848716dc29442178b6e1492108c5b70a4d078e2dc845a83a716e422b41bb8b7211620d8c5bb05c1063e2dd82e482d716ec16f41698b6a17820b2c5b50bc9058e039816482bf01cc0b1415b80e605a20acc05f1b79000e0018b228217000c59540e585523b42061c3f1085d026e14380cb013502ee060805703aa09846f6820e81370cec15840918cfa1952040c0e1085d00de2f985fb06a5002e1ac85f506a1002635786cc800b)) (q (ReplayFast.packedGroup 6 0x24125a2c0cf051239f247cc5710ad223e25a0cb410d191b162e48439098a1b143024b21964215b42b4890096871c3c70188e6903b1304261881c8d171a2c16c4447888e16ca5a0cdf909412cf623c848d103d2cee23e8493101d086e10d8540919b175c2a048cb919623321c3c01500560e1a234c4690b652ce61bc8210966f12345984b35955215b44774aa189222a824dfc487137d2cce16085c505dd28ee2488a3a92af24e44ab8487127d24e6248848b1271268e24589a2966320d42438818882f105c2704b2f9662121c2488b2e96632ccc2458b3096672a1c2408a9e966311e455e4b2f88fa2a324e6c5bf0b8a17044e6494b8a0e07cc10849439286254c25f894a9287130c2608942965b1254240881e83d3141c0f44b17962e0fda14bc367052d2396583856d12191dfe3bf856b0ada2392595ce0709412ca6570856d11f5241e582856d1215238e4718906964f15b4469453f8bae087428185510a7d23f647e8aec964b051c6d048fd8ada23f2591c55302d11c562a9871485c3154c1704671896619c213dc36704f52b3e21e8ace96432bdc2b889049637175c28585b29503141c0f982b0932f15ac4cb4a7d809a06ea300c5770b8e180253bc1ad163124c607e87de8a0314042bb8a7c8c8b090c15883810c8923fe2eb8b1a8387070c27b48e785820b5a471c56b0ada239a465c56d0ad6232a470c8e111fe15c42b788e291ff23fc2b98a76920f241c2b98a8091c315ac2b4856d11c123364668573126101260248088963f0aac13b4b1b843a150258cc31f15a90dbe1b7850c86db381c22841e183fa09da079c36d01e607841eb4a7b862629ea58bc3d708220fe258ac0b5066916362c686048cff0c4c33f4a7394e62c1257dcb010a922bea589c15504992c462b48afa961f069c1a046c18b6a1b02586c5cb063e180a2c3ce010b0d2c2e04a8e090e811b46368872096070dcc6f84adf833238aa56dc0e108612b563108dfe94470ae45114acf8ba211aa55ac577154d2ac608180ff0f892a262bb895e899f11242d944ad899e12b2317c31d0c0502be317814c803b007405782528cff16d433f4a7f849a38047714a7d872214da2b3c5010aee159a53dc2b904fd29e62a882b094e715a457c4a6d8702082410846d18da21d02531c8c502062aaa525c191017128ce6f98dfe945707f41084a2783fa0ac2511c1fd04fd28560d68174941f11f454449b5936a2302505c9ef14c128162b48abe9407028c0508253004e057a4f7c56914b5279615d827e936b15a445c49ad8ad22a8a4ccc95f0aee259a4bbc95b0ad2258a02fc0cb00bd1e260348788869f062c1a744f9850613e2019c41f0065016e038805a92e303a44f2478f874a26b20b0c18902c11d162dc87448c4f00e431344dd81961372268c05909a101fe01c807e8e5b067c3c7470f863e3812291c1970a45132e05e84ca8cef01ac0378b95172601b45c48ef3170e19dc5ce85a70b3e1cb20adc5e902b600a471680b507ae066c002426b854209aa14fc3150e1d067630486e682c706740b14271853e09c246ac04904151e6e035806d04990a8e20d82a301711cb629a85430f3d1b1e2d882fe8c5f053c094462381ae023204dc2570135187615185848b9b366c6d385651ac5164e2c98af70ade29fa2c9c56b0ad229e22c1c7b909161f0a2c0c4b704d914862e685c30b922c0a019c3a10065133e29084ce895b14842568c968a430e944bb405b80b603442c941139c82044a276c1d50522083a26dc0d10c45119e25883e9887e09a21d6c5b306d20a4e285802c84eb067c19a41478b0202dc2c14145808e019a058c1c90e7e071a04fc5350525017e0b9805e810f12ec0dd405d8932136a00fc17f01961aaa007c5b70e7d000e4da800f0266000c02e805b074a31ba007c99900b6000c4e480b1013e10c400783d9136a016c043814718ba00e402e8c6f01ce007c639814502fe01fc22e862f1736043a00fc0870006017402d84f102961b1c13a400f810e000c058809f00ba016c00f800f085a0e1c37c814509e2052c13acc8108c21cb20a2c05b00ba021c6378003028a25c20a3c0b1013e030a098c18d08ce043a043c3a50007280c4da805d19f204c4001805b133e052c3cd84f10d8e021c6c940ad87ce0f3c33a838680bf098403e403380660eb41d98dba806736cc1dc8db6800734bc46a8d9100ba000c0bf8cf8800702c404f8431140626d409d80c50066000c028c5210cc5000e2728a03136a04ec06280ad003606cc001815f1121000e0b6813b00b6000c056809f00ba006c007808907e20fa4028805f1b8a18741d88c331a0e13b46da8147010f118c396405f8762349a028c09f001e021c0b6813b018a00cc056805f00ba014400d826f04ea057c6948d111a2e349c68a8cf106be1af407389ef0c49280e02d8c7c80ff05cc03f49ef80da0764176407f817e01fa4f2c03902e2041a2c5c039017e162a4efc5ad0375276625d861286c713341b1864e93ab075410749d1848236fa4e4c3a5072e31ea1d7c3a3075e32324dac05b136731941d28ce292e325c463949999332267e1d2899e935b0ec41dd8db6933f0edc6c8499b85163a42371c5d90dc51b3636687409333016c4cacc7d073a31fa4c9cc95072e32424c5c5c51d7a37fa4bfcd31074234ba4bcc68f1bfd25de1db83bb1b75) (ReplayFast.packedGroup 6 0x2fe618e8bbf1709132e77884ca901f25944078aaa97ef036436a45438a86155a5e8c1950cd104460738110903b171475e88e6803316e400c881d17a203ec44e4bd18b7216ec49e401980322f4400c8bf70b72040c40b4bf78b7216d42c14bd18b761f6a40ec5b50b76123c07f80fd10ad00665f9806517ee16e42db838b06ce0d742da881d0aae08bc11582310a562ef45e88bfb182230540ea8285080a00647478392903b207460f4bf7981e0e5c6084bf5850a00625f9cb1d074a30425f8c3f107a52fbe0c58b8a97db06f426b84f6861f1714187481d903a16dc2dc8beb89161534551483b891e20ea41fc103117920de13b8b20903b16d446285b50b7216ec555810312c9203e07f883e8f771f4c3dd8103101d12fe40e84bf106d2c7e18d8dbf067e08f458f453d802a14f20e4c0d90391133e267802c97cb174c0b4430186760a1c1804971823a11c2441c4c1110506e619082c7061106d64b881b503712f8613080c11bd925c60b981b8915f35dc2998d4a8f4f175410d8b4900591d7625d81e28e3b1e9c38e46618eba13d2308c61102e205b46564611994605cc68543cd879a326a233cccd02de33521e6ccd702de333a0dcccab02da327a0dac1711a1104be1ab868880fb00c403e405181d6043a000c001027a02fc4578beb0002112c2728339025e01440d3814f0c1a06e4331845712e212dc27b8be517de31b2028c4e5067202fc000803917d604ec02881b88003069c30684b709f6069c3068be5017e22bc5f5833909ca2f840be81b50cc218b4000861118cd000619c80bf17d6139445786f9034e053c5f0817d036a198431688d11cba2fb40008bef17e100062338c6b079e102c6348361093a0f340ae80010ada01f25f6c339017e2fac27288af17da2f825f8cc5f026e11943dd4bef8df212dc0d0826d088604925f6c17d036a19843168611806218425f5c1a70c1a05bc0b98beb17ca0e946674beb834e22bc0b781730c1a2f946304be9893237125f2c4b709ee058c1364be380a206da5f0cccf074a31825efc0a1016a10ba5eec0f102550a5e208829697b718345d84b9d80262e725ecc2c7061504be073812e973b00a41c4412f82fe04bc0b98039173a06da457c4b70cb612dc30681a7115e183425b84fb09ee104c0a486750342138a5ebc3e7085d22be00384fa910f22bc3df81af110d073e06c8193039d153e30484fa8333140c2a782b081db03b40cc4bd581b2073a5e9c4c30fff1ffc0d781ad0f751ffe3ff81ab11012f3e5e78a59101206ac4474bcf979e22d40d48836979f06bc0d687c494f3140c53c4bcd8f2608ca5e2c55f17891c8e026820a8dc317440b245ff84021b840b585f50bfe0ac2370c5af056111be2d885a508dd1336266815d1cba1b821e1c3c30e452f2e30481688ddf14d42988d948323172c3778e04803706440af801b0c512f261718430978f06342318b8a977f2efc35943e989660fa25e2c51308b125e64bc871e9787380c04a4bc18f4e2e125dfc6a117712eee0818dfe97730b0c1854bb798ee14d463e44ed83ca094a0d2c1d5034a13b2511c3131445017e01c805e976704bc5d9405b8346016a313c0bf0c4d210e2588842976b18246fd40f580aa03d234cc17d0d312ece0bf8b8a8dbb01ac36e4bb1896e13ea5d7c1fd12d52eb6081809497570c542fe4ba99bea0252187c30f0bbd1a2e3458b84974f04740a54ba5960a15ac5414ba3898238121fbc07100ee0fda08fc11f08e12e8608f82fe899f2dec2674b9f86fa37c247fc50311fd105e2df841691d715b44754b87886e11424dfc4bd09ed1f8618e87e09347268c4df4ac58a0e07dc1584a69970e29a2223c5d9088d14862908ac4946f122c51b484389a619ea12ecd41198209746b147f58fea210c6394b9d9c76041a5ccc37b088206ea4f8c5730ada27c22c7c58f0c092e3e03b8b8e972f0c741854b95882613825c9c31b123106660cc8124972301346f84b8f86ce00b25c5c0e7021d2e261508252969b2d340024b4b85fe0bec0cf8124934712444d146218c420b5a561c0a11695126e350870109360c2a20bc5211585093e20b824e8cbb172c32e4b8794620c6c4eb447388e62cba5c2c31d068125fe4bf8c72970703ac00f4b6f8bae2dec2d94b3796de2cda596c49116592e0617f8b7f81e216ca267c5d9099d2df616582cd00592dee16782d1005910b6209842c966f27a4190898e96632cdc5988493153d2de6394816b059600b25bac5d908920b442d94aa196ea122c550496f863a0c7c4b749bf937e26a25bbca3b1482121c52b4a3b891628ea5bacaaf090e2bca5b6cb0d16da180a414c31d06111fee18d87fa903b207441484c5103d2cee2438b3a897f20bc25f882696e72a7423c8aba93b7276c190898096df0c7c5b6c31d12f92dae16882fa96d306541994ac58b822b125b3c1fd04f91b46368888296c712044a44a8d951a12345b14b658916125440748eb891612044754a37890228da16ac2d508a12a36546848310312d8e23c882496c3170c5664b5f8c121a5a561c5c715852d6605180a106692d5e11c86d504692d562a48afe96a712f43874b51863e0cfa5a7c7a70c052d2e05284e28a1710a421380b88a1317542d982938a120a4a10dc50b043507fe1bb81ba83e307c40ff802c969314242a04b478bb23842482c5710ad2))))) (q (q (q (ReplayFast.packedGroup 6 0xc240ab81d70019246e5c989229223246c76b89108c7b21c47748b788b1f163c5cb42798c7a09e243cc31b17b1215618e831b10d9129e0d68b84821304242ec844512e2129c26986750bea1b9c3dc4363881e0d8a303cba9141111ae2aa8a26871b0e3443980ff0f690e3608180fb0fdd042633a831506260e3408489e70bf62f5c235846d93fa21e4081891e88d72864517887914ee247a084c675062617ec236838d14ce0c845eb82c7088a2ddc2e8846b08e212f4084819088db17ec1c6860708ba126423684bd10ce134c42a8af090cf0c6c163893b0e1d21562fd838d0636181c23684bd0cea117412a88550e1e1c7c39087250d1e116c2128bec90ab2ab446381ad02062b52303c315071a181c2fd8bf112ce2cec42a46078bf62f5c4aa438d862a245433a8a0b17fa17d4303896d09120e344be46078cea282c5fe85f50c0e26ac244838d13ad181e189898d0cea2ff418e82c3088a17ec4338869035a040c5fc834102a21acc35882690d42370c25e89a50c0e0c22433c31d05860b64196868d035a370c34f830b0612054413484bd10ce181e2ae860697fb17ec4de8bd789a611b2505c315062617ec12a8a0a93f727ec5dd88769417282c588cb11160d282e5058bd717e312f42364bd788ba2f5c38f87210e4a1a3c22d842512ee2f1c5f6c2c1063e19743d483411bde0b645eecbb301960a14326ce8b0c992f5e3878bc7938a15a44e74bc38ad220e25d7c5fb0cb52eae1148ef304f12e06148828d1a8d280e501827896ff20cc40281ad0f810e362e8838c8f472f0c43847a182da2e1233dc7a10f45129e2fd846d888a19ec253846c96f30c745dc4b4989222ba24cdcbd906120144720899a940b0c8470243c1940a2b1a107c291041d0e7e1cf83c0838718340e14205862a08120ffc4bb03fd073e0a181ce8bab17545a44b6782662f1a290c5dd0a4117fe2aa85fe96cb167c2d38541028d2d5606b8bf0968b12dc0f14b1b85a22e02546c403168914862df8520936326c454644a9859e2c6a079c4a901e50d8e1b18b8a84b3034c1e94051830a014203ec25900f92d3e02a818b0d950d2e025836707da0e221a3c347069617f2363c5a30d8d219643283a5073a0e5c647486590ca364259ec4b70c1213d259dc1ad0d152cde2aa816496632d7c0954ab197ba09b2543c5030ca529a60fe80d494bb087417c4a498b6e371a510c4b709e9085e0f98216838712dc0e141e186260ae40f04a09820605d2500cae502aa231a4f1cae702aa23222bbcaff0aee2c124f0c4150861277e5218103111d209e547848f104d26c62408b6490272cec59e881309062a1a4c4c2c305b51c462aa8710930f08cc152821e902b16946fd41c18382205216ac16705aa1c0249dc1910e3e1c9434786a1084a02545c28527172d08fe18e823e902b0af41ad47d982fe06ca2c8ce0d08131c7c35086d90b210d7e204835e8c2f028c30b4645804e00ac1c3864507151cf639e881501fa040c3ec4815902a03ec49d408d81a60232354c6a905f107c625b826d0b62110422181f08fd718ec10382108cf3081c2fd87eb0cf1260e2ea821d1c2204744b9c5b108e124de4b78982926324c42a6854b15e924c65aa8af8842f18ec10b4929862a2de2457c37f010d0c46188818e87f317cc1fc489b8bea17ec5f643059afe358c1828d1e912316fc572466d862a19b2442c88501fa03fc42a4885913a03ec49e485390a6225c07d893690a703f407f8850901329c42b78ad88ff7130455d42fd8b4616c417e47eb86f60e0c5bc47778b762eaa0aecedb066502460dc8ed7048a02440ae44e183461382102c20502d51cd62d785a105f51af60fe8a7884f70fb413d46bb8e6a1ddc18f83210fd90c060b98300834b039c17581a486bf0d7c35d408b87da022a086c10d1c7a1af23f1c41117ad1f8621784b908610a76071829c841f0bac107429d853a3b423dfc19f02551aa6113800a81df03bc5bf445583020a1c22a457d86d21aa21b8c28f048a0dc42be429787ce0a5a3dec257095d19463288bb88f732cc424584950922204a37fc7b90f7a12243e141b5836a1bfa3d1c9c714ba0c6c51047a18f42262419089e28f430c7c18e89748eef1cd43fd88088e6b1cd43f54773966e29a23b6c987064227823b4c4891252122408188848ecb2904446810312591d86395881a8eb72dec334436b81960daa07ac0e701e918de03686368eab06f427b473d8f7e226c07f88528e6b1f843f1472b956224c442c471d863a0c7c4b946f39356280418d8a428de328244d8831b149107c60f8829887830e841ca8c9084830054015838a81531bc437980a90a8a152c5d787a080f71cf439a87730eda1da43ad824100ee01c403a807300f632d464e83c102aa1d8237ec4bb06fa0fda345c71d0e1d18de14680f4865b0b0c34542bf8ba60592054c637065a151405487110f5902a6378832d0a8a1eb4054809d00e201d45f285f516ce0afa196c6f10a8a0cb42818a270de50cb6378807100ea15143798a23144e07f42d0827d0bea05a405480a7065a008c10f87550eee1d943d1831b115d0f3644883cc8c6f1bc4379807100ea1bf2268c5d30a8a05920b0c3130c6d04e6268813902c10b4e015802905a5035625d837d13be194a00ec01d0e55022613e80d501110b1618e8b4f170903de16280f705b1) (q (ReplayFast.packedGroup 6 0x834155854503d608d209bc31b0bf617d409b885912a625040aa82db17b212f435084f70d662c3a09bc5c50636139415686a11b7e2f64087884f10a210dc183855f12c5043e16385c50d3205540b68853058a1a2c1b186e882031be418d85f50bf60cbc22e880f113638b4087896912a2215c3a6893f0b9604040aa82db089e3b5c25e84c9098e348421186a109ea13dc1e78b550e4a1acc0d38d2319422db41a183e101820a240a9410f821e2abc08188c8821f203c096831b058e172c0878b8517f20b1434586b304f222b424d85591185043e18d82c709ca069c27b84bd0e1e1ea40c8871f019605fc5d986a117362f6433182790365010e006803b020a0c6c16385f50bf600c40ce810908ba0c54087804305b21a343478dc30d221a7c3598dbf17b21e6c4f185cb065a2db4387865d1dd6103c14781371705010e4b4895110ae055476b86a708460f2c392804302ae1c3a087c00d0076041408485f50bf6117418a8255021e05d415242ad8bf617d4359871f0682055c43842a58b8a0c6c18785df034e1c3438584f70d42370c25e8bd910e221640aa895282eb095422e803b001a0414087854b0b8a0c6c16385f50bf60c5424a854d02ea0a9443884bd09ee069c5c286e90d661ad4350845b13360bba152c95d0d7a25820bac2c70e3e1c84350845b05de266c178410f8b8a0c6c16384e905b21a3434786910d3e1acc5998bd906820cfc142869901d604dc065864d021d041637c803b001a17d42fd8315033a0c4c0188105055a04240ba82a4855b28c44908b191bfe069c34684f71b862d4a152c31300620cbc0828cde82eb171418f891b0de6285c16084371bfe382c34686950a8a0c941e884fd0a221144581867a820b0c5437c846c801b00ec18a8031062604240ce897b0bea17ec0ba831d055a12f4082800d0f4621ac4dc8155054a2de2006c31d020a139437c800c820b244c426885d122d00360068103061626a40b6863c801b0b0c18e88610e621cbc435885f0b7e21c4247843701f2041438f87210e4a12ac34786a10db2109416b849f170a3bac1b2800c855b17d42fd84f7034e0ab437c891510d20c2e08189a102aa2fe2156c31d065a244c426891702aa383c2df86571b861a7c301830d0aba258a0bac9bb10da246415681550586025434686951bf21a7c1e5830b02ea069c27b84bd094210dc37c86f2855b1be41564309858e1a3c35082d917b2055437c81d0854b1a9c21183d50e4a1634250427982aa2a5c0818950849b0d04731874080630c4c018889b023a176415241d19532040c4a9418786263bb413c40fd8ad624ca021c9511c1e215a018c0310076042418a83130bf617d406486f901fa061c02184bd03a21f1444f848f119107460e8882f1036192c3ef41d1835207442478ae7049a25a20e8c94106122a620c3c3150e561d8444f80fb128103f618a8109007600c406486f901fa203c0c384bd063a38343928425170a04f43e0838d02da16420c3c3130bf617d402140fd806200ec18a83130212032437c85fb0bea03f425e804389ee0454090804281fb0c741f280fd03a2123c0c3884e81fb254442b87dd035203f21f2c7a307ca20643e1882d02aa10dc36b8b7887cb1e8c19681a9118907463d9885d0fa9061e18e81a901fa25445e08e0c81fb0c740aa8e0f0cae370c34f858e819317d437340318bea1b9c01840b19452014e2b589f2806317ec2fa803109ae048427b804388de2f42018c6f90bea17ec1898607022a13540848e2d00760c542fc85ef04aa1b6c07e8ccb00863194029864909f6339c05880c90a8e034c06f8cdf193233740c3828700620f940e88ce48c930c5436d80fd09e2334c0d487ef09161fe2021c315021238b407e8ccb0c921d940218c9902de334a3b2c5fb0bea372c27d46db8f6a21cc247887a8c9317ec2fc85ef01b202c2303c5d90626226c08e82a592e619245a382a5066500ee37c803a851b2244705403b862628fc0ce8313062a042401d8a4f0bf617d427b81a71222122c4f4892d0eca383c32c8df3175909360aa81030c0d00ee0848315062612f401d824d1002123451c424d849a1ff40ce849514810936126848d0f6d0936126848d0fd9093621b828c80770c4c53383130212293c01d811d0bb2093421a8470849b243c18a85f50dce12f4189888f1482249443f85bf0586055425086db0dbe12ac211824d0abe28f2447c90f062a0c4c25e888e9223122c446488f91160a364958155051900ee08484bd062a0c4c447819d0075192e0aa84371682025216dc155086e247201dc31506260954487888b05b6261401d898085b70c8416d8a4110ba28e216dc5cb064200ec4938605020625e2146c4a10206192c36d403b886e055425086db0dbe37cc1ff84231dae24441268bb9131e0b0c0818179051a16fc16d84ab00762f12447c991111e27ac4978a511486277c21b8155094228cc36d491d8dae2f62487c31313cd21760aa859086130554184485b85fa0a943634855862a11b2408c90f10b6040c4b642ad923221b408189aa84271f3c10941ef83de07ec016412f81960ab409781b68f9f2154447832110b90e36429881102061f5207ec0fd071a1f3a07ec0fb01fa2472330c43d0cf90f961f283fd02a50c260ba86590cae37cc6fc8b2a822b198408a4157834e26fa006c0cb0616) (ReplayFast.packedGroup 6 0x12163f7848513ed020e04189e484fb0214129c27f04fa0ad4129458f8916125440d458d8b0226c22bec48109162a3a2bbc1fd0efd157e2b58a348ab326644b1454b8a96269a2a6c8ef13a227f22a5c48f0fd114fe35e877e8a5b26bc24287e887c70c4c15c83e28a532a8c23d8abe8a1727f4379831d13b51426537856b158d1326160897a827303ac09c44578a12152c2a68af50a16151426481fd04860df422b411982322422285c5090a96122c55344c98a961324284c5090a9a142c29484810d7a1be455f45298efe15142848b210a4f140c5cf450b8a161af42a2850b0a12140c5cf877e8a23125424888328a1715345a443658b720d92284cbeb0d7a13a62458b3489ab12c43bb44cf89162a8a17fc22305fd115e3af8afc8893112408f41d98a9613540ec845715fa133c1be875e899f135422b84cf03fa132222dc5731509076626a81d908b6152c553445b8a96116a26ac4570a8a23fa0ecc45703b213542a5883b154d135e41e856d0f951306260893283b3047422b85b70152135c10181f303b1135e08e84570a8a242415844d58b6e1514281821d0a7e17545b28b750152151453c8a81040600b2267c5450485132657e856d1205047e2ec811e898f221c0d481ad106113062b58962839b029405a81cc895712c42fe42ad81f60ab2252c00d04f9128625d826d093f12ec10b837f03c511c623887d1090a24d2238c47b091e1f4a237c82708db11ec242881a88b711ec56044578a9a177449884511306125441c445189022afa226c2170b01111e0e282bd001510ee58d8b4a88130c845d184c102aa1022207c4b909f50f9615c8bcd14f50f8e306870282ef05dc2524365887a0d921eac21704d90f4e15a82bb017104a60c9812887a3029405a81c6877f0efc1e883dd07b632da1e8cd8507c632ea1dfccbd1b320f7c6c34249860e0bfa106c2bd0491000e001820c80eb000c03a42a380060a8a0ecc00303b107be00181ee83e3000c0f843ad800619e21cfc00312510e3600187ea86e3000c322429380060a4a1b2c0030a110d8e001861e86af000c2be429d80060a721a8c0030eb50d0e0018b6e867f000c31d424980060922192c0030f4d0c3e0018b8e8617000c5be43098006142a183c00316f50bc600183ac85df000c39b42db80061aba16bc0030c510b5600185e08537000c14d41238006048a163c003077d02e600180b8805b000c016421780063702086c003042d031e063810c81df03bc09242c582d616c42c041d183a23412019c033073e3252157c32f1aed076e2e88b3682df141c0ed82b082db05b40b8816f19b105b664c816d19610ab645388a1098a22d2151c073149504064a18101129909e615188d704f10a96006827e854725ac1c5427992d60e22122c2451ae60a3c6ad424585060a246b3421380d201bc653420f82aa1b120ecc5d908e224242d485b103b108366e081ba83b3111c26741d188c611946d741b3832a07320c8c18b0c6d05d627d819709e9054e2aa8be4826f0fcc1e94113892a1204411410f862a1c22084c18b05d6044c107407580ea0a8a083c0a1016a10c2082c2130f9e21f2080c959098a2512064c5b90bc5026644287c102061f6a048c577161100c623084631a0500360648031118a003401881090192041c0828099143617ec0488ad302aa040c5d6868d0d2a1a7c1e581008133121c08381ad006204240648baf152e27fc0aa80310192041c4ff80990209041e006831314aa00c41898a650bea0c4c24382e5147d04162fa86e7062a00c44b2410196f22854579409997f22aba048c65b153d00c6248800d06262954048803101320254346869f001a0424458810102aa2b42080cb7915e102660068a19175e12244fe4091862a0034021c49112a900c65d7800d062a24e42fd865b001a0c4c0188a3a80771d5c55440318bf6010c32d803b00621774006810913460474248848b152222640aa810101320242080c5fb0cb6003401d85dd063a2a8204cc1a7029102465df83408087177400685fb0cb61ee201dc5fb0cb62152018c5fb0cb60c54236800d062600c418a85fb0cb61da451f403186360b1c2e2800d08ba0c542fd82550cb600c43508dbf17b200ec1a086e90d6a1ac4099805108b6191c1778ea305160764122855f064a1134084889d02aa2a5201dc2c70b8a0c6c01886a117b21a640748dbf0d1e177409e816d00760bc422d86b5067e032c14182af0d0e1a2422b8357036612244278107007a239a01dc16d027a03a4036868f00aa2ecc29386470c820d44294895711ce00f40eb81ed05da041c289843b05a900c618d82c70b8a1a6c35982ef05e20d045ee833e801b042422e831506260954272803b006206740068105058e0c6c02186f90202171409b8153055a1a3c35088e71b7e2f640eb80e90d32043c0ba8867099a225c04c844d089e0b542af809082eb0c6c15686a117b203a434788e71b7e075c01e85c5058e07440c8868b02ea126a0c8c5fb0bea069c09e84f7020e12f431f81911cce2eca0e8c31b055a1a3c47386a11b7e075c2e285fb0bea10dc22782d50abe05d40d384f7097a0dac3d441758abe171418d82c5061e1a2c207852d06e1054e37c810106360cbc0a9889f0e56226c7168a011a31054e22e86f9026e171418d830903a21a6c359870d02aa2ccc19f85df1d6e))) (q (ReplayFast.packedGroup 6 0x236a0d4c1a9108d1776314871d0ed9172e2ee85cb035e22ca2e5c8070bba22322bcc31d063e25ea2afc57111dd144e2e587c2831f05d40e384fa81fb063c18a851301f90b2e382858085330c3c6ef40fd831e03f414c85f5102903f607e8311065e157a07ec311003e0b2c07e818f062a241a165c18f062a144c0c785fb0af21bac14c85af059618f231fc1cd15b518f60c78315164115e60c783150af20c440c78315003e238a07ec60901f918ee05b8b148c6f2ab455a8aa88c53287452c831b138117fe05180a50b11178e3788937064225bc4ee418f821e063a044c08904ed17861f9825282b3136c0ac418f831e17fc590418f8622063c100801f0d9d17760d581a914ad172e41a81ad100d16a64ce8a85064227ca2bdc4b90d8115e62ff88e0895717a4255455f828e156600f8773012236022a6c0db04fd14ce26388028a63063468e424f849e09a2294ca830ade2be209acc83026a34ca188c529062114be67d8d7b05d6354a09dc83906ea205a09ac13b026a33221d7c78f075e0eaa296c0290715135e26b88328a53043c289c2011641138604386fd042d135e210880c886b2cb421a44c3898614c42998d968987353c2978d588743353c1d08d52892b0a7c0838e1908610ee64c3835287571e3c4c941f1882613da019c1f100660ee41d58c7a89272b2c57184c5161110d621a849308fa209221ac83509062af21d9cda11b3215946b0439f933e26521abc37d08550d0e0ea859117e90cde2618d92861739fc48142cd959611e455542c588422a0a14fc0b71d850a4e0d184e1016e0cda12dc84b1b3909366cb8d590a66369a0fcc1f9090e11e455c41f9941e2a6a0f8cd9f18fe0ecc6c340fd8b9e2c8a07cc33f060e1d1207bc6a305260d0a029cb790f42025200fc01f139e007c029848b134d014e00f80f7164e29a402940f7803e2f1a029c787003f03f407c80f7003e171422b80530bbe1c3438986a1084a07c40fc8a29160e36fc12d8eea83f308142e284570bbe1c34350884911da236443c815102aa2ca423d884311e507c607b877e81f32c8407bc5c5003e03dc18a805308ae177c38984250e1a1a8451481f9163d03de07b801f0b8a115c4b182c101f229a40f88e0a81f3007c4b182c101ee171422b8e0b01f207c64608103155103e64b18af708ae207425d82c10b8a177c3868513086a1c0207bc01f0b8a014c22b85df0e1a03dc2c986a1062a1c4c212820701f103de2e284570bbe1c34347801f12c603dc07e801f0df205ae2408ac681ef03dc5dd803a81fb007c03d40f9963e28a207bc01f118101ee2488aec80a7298400fc07b01fa007c0f880531112122c2e284570bbe1c34350854c803f014c03d800d03e205ac22b8495025a01ec07e81f100a622242e285df0e16370c07b845d003e1af42ac401f8b8a177c38984250e161a446e1870d0d1e37fc5dd80f90e72231c18f8b51049a2c3432e857b003d03de22e889d0b8a177c38984250e161a446e1870d0d1e1dec556893d063e2d441268b0d0cba15ec07b801f8af2007a0f8c5c501fa115c2ef870b1b861c3435085691622287c6df855d161903f62f1807b00a603f400689ef02d7081c0b581f10b5e2ce20f8c207053e05ac1cf85af14d903f603d805308ae27bc444852c80a71dfc03d85c508ae00342af85df0e1a1c4c35084250b2603f41038b1f00a503f62e284570bbe1c34347807b03e21be42b584d701f907c62b5849114e901ee2e2845700f6177c38687130d421094185849f03e208144758205062a081c58f81f593fa11ec50341f18616127c0f885690a5107c60f885691642160422185b10b52168c3ae85bb062a0b140fa835709021e020f8c5dd03e2081459742cb859a0b2c1088379070200b2185c30b0b961784102893d08f625222f0c0fd0b970c2c22b881d03d6127c2a5c0d5075b122c1d644d780762eec44a449f890214221d6c48115150c2e2b4845083e315a42408491156d01ee52289ef03e201ec51b41f188ae07c42e285df0e1a1a3c2a584d7125507c60f885e2840b1bf41be866b1296127a0f8c9ef03fa03542af407b8cea12dc10281e306fa01ec0f84205875a0a7c10382050cda2e641c1830a8a97220423d887e8a5b24ac2e285df0e1a1a3c44584d7977628fa24ac4d7092a20f226bc4d70a96135c24a85cb0a5a22242b587e48a5b135c29645cb89ae12542e545838ad2265a26bc583092a135a2c1c5c508ae160c18a84950bc2081c31485df0e1a1c4c3508425163e1fda314c4951009178624a8bc28b07115c24a86290bc2160c24587d08b0717142ef870d0d1e160c5dd88168b0717742c145e18b8a115c2ef870d096e1be40f185690bc20df42b584811015178634784810bc118a624a85dd0b8a115c2ef870d0d1e18a437f8817177618da314c62909761d4231bc4890fad18a632d8b2c8c3f06ac46e460783520e3204cc099110a205a2acc559161a259a2f1c56d11bd05660ac82328bc3251c45186fb104110d621a826c8bab09dc13f81591799172e2b487e6871b222c0d788b0840b0c54394838d042216bc102407d817a01f21b8c02306e1084e035821283ff11040ff4591850a2f820d2c057034913360c484cc86e300541b84455819611521d6c29f07590e3614f838c8a4f154429343959b1636541ca8d9e890b121423d848f0fe1) (q (ReplayFast.packedGroup 6 0x7a417d80f3003e02443b988c519da34940b88cc48417169c2f485ef0d7a07f45138147042201e4002827b040709fc118806080f316ac2cf84cb02ba0cbc03c8eba83a307f412941c5838a32141438cc2838b2edc1438cb90a6a32ca0dfc3e7079e19d41c241ab8ee601ec33d4191893213620bec0e9093a13320b3c263068902562c3809482a712e427b41278aaa0b7a091cbc1047d04060b3868f06d90046008846681e31094200842300a50126069804881df14d4206821481d7016403784051d25031e14289d4818b04b4443848f0356294a05dc38d0356181c52a404b809a012a018c03103a102363ff881e809f120c2f14013802614b201bc0a30bc900d614280ba8003000421a85d3087637ec2f9826d1025002e118822f04fd000e25d88e08003002c21a82bf0006000411282290456204c0e58037049e00d201bc42b006d000e21a82bf1026089411582190976013c2708002809f08641bf82170afd00de26c81cb12fe26cc5e78037020212fc5e982ac806f096c640400b886a0afc0058812806b10ac4d982e712fe1fd426b8c7f1ad634f467d80e702fe031a005c00b0002238410c82170b720dfc10e822b10ca041c077849e801715fc470400181d6076401b80c5001603ac0ec804f0b6e00d4281803b024602343c986d517ee330406e8d3300020e52046c04f01d6076400585b7006a031425b853f0a0600ec091823901e202346608b45096e16dc000834d1a6503c62db80f1173d048e28f867c81e30d1c39a40c5818a002a075c00b018a1c4407589b081db0df4121404f80161c444d8821d0432002c06284b701da00ec10183d48077035401d4003809e000a076c00b018a03ae29f8152818b1c4421a4037813212142378b0b08e100d62d183e8805f1304294400b801615cc017821d1bfa00d4363858c806b0cac09280f10b1900be005832b0ae618346fe82e7006e1a1401a8793005e0af411682311262019c6998cc1002a004c125812519d209740938cfe805f00d4017860d0d0a0d6c3c9855712622d5c6ab82350bfe09ac6d38d630e0e1bbc18584ae806b00bc19582e7006a08342ab893107f6355c11b8c831a66015c13280c51ac601b4174828b1cee3a4c0bf817d19fe03b468f40358aae08e2017c60d0d0a0ca419c872d04e200d43c982270456088c4988cc11a66358c17b8d6f19fe3504141805502fe00ba01ac60d0d0a09c4396821909ca03ac19c8229044224c46998c8319fe04d46a080c5006a05fc5f140eb8aae24c411d813511aa1c1c3e54037801615cc6fe81c5069200dc2ab8b56806f15cc0e28dfd006e019c0238b45136100de10c800b0ae60d246fe8557136208ec25b858903f60f52005c5730c1a37f41738161006e002c1aa82b70bf613ec27b82c70246068452e82f90d521fd42ab893104e234cc6418d1f05ee35fc67f8d63018a03ac0c840378ae606fc01b85d7043a29745b58124806f15cc0df84471bfa00dc0338013024a0bf42c640378ae606fc6fe80370aae24c44d88c1f096e0d3201bc60d02c200dc2d682f9046604940138013041516b610c85898aae26c411d872303c50bde1fd85891b2a10346d340ef85ee03ba2b9cdfd08690cc60ec83308a37155415f416d82da343c0b686e519a109f619f851b04f915462f484b50cfd127e42d849e86a317641a8453f83fa078477983e488d30c1c23445018ba62f2a0a9c60d02a6238c1be8b448787172430083c30a0114c606a83868a0708742818551119910ce45d843312b90e061bc8381060d10ce0818aa486a30b445d040ef81de10cc092412182420d4221dc5d30b6a0fa62d685b10875093e07683e9049d14562bf838903a5093e259824e858b0b1457741e583ca0222127c43f049d1446544896289c3021400143f7802200941c583f68237046c17c8b690299127e19982fc8313011c1c54185830a14c46774185830a062467e407b803e115c03d850f162101ee2b480fd00f6258c48287410e1a1a3c1f1849e89930b0c26444c7801a0c5a1b6c10305ba14541b644c1870e164a24fc83d11821bec4e7410d86fa1382047c015021901e60ae80b5065e08742928079011d069601e81a4891f0ce4263410d8046043223dc22517550236311808d17b50e1e29f803a83e315cc474415983e213ea08ec5c30b821e0a01dc49f023a00ec0ac86e30a21047601d86f9093d00ee08e803b0a42115c33485df0e26109438686a10d1e03f45568a3f113a24f402989fc823b00ec22b80fd08f614842ef870d0d1e25245038bad114900ee07e8457007605643bf800d023a08441c38ba709b6094a058c48b0c6d00ee01d84c1091e02640588b0b1081047e21e811f06f70e0c1bd80f88cd319a415c877e8cd31dfc189827704fe136c7798232823b04744844619823a05221f4c1a107d111a62ec84690cd1132e15c861882b3007c3bf8a7b03c21af415c8158850f132c031412f850e0cec097465d8bf609fa326c14f0296064c09545738ae62432325ca710ae623ea324caa707222a2a255c60d095519164f888da8c830da430dc1df0c35012e02582528c230c246ef42c984460b240334467813a019a0d7c4b7035e2882100c61108ce3262087c53d06d2143207ec10f1642080407e42c98a8e0bea07ec2c901f906be561818e835306bc0d4463d8ae2234a314ca1f0ae2) (ReplayFast.packedGroup 6 0x352c03982d50986355c1178d37007a00fc1e486c90646075c3158d46807f017c03982d5015a00fa02dccdb01ce02b46a88361080a02ec02f86bf0d8623446f283c9022204c40288bef05ce35546898d4b00e60b5401fc62b0e2d00e60568d5107b200e46a683df1966136c38c403999ea00e46a983d91a9e0024695805f007e32cc0318d55031a016a031c4f10859016e1d28c7708ca336c0568d51080a016405d805f17162e6c1d18d57046235242178789082a356201fc03f00730f640568d51001234ac1ee83db196609646a640098162038c0318cf519b600242318bb31736198c01c80bb00b6024c3ec84e5015a354403f8cb307e210aa02dc00900c633d42318cdb01ce02b46a88407030601bc05d805b0d55018e0798039015a3544004840719b6139c031807d02fa344a03ec0731a9e00242738039015a3544203818300de02ec02f80590746355c11782311a6e3524065808b0a76352c14480e51ab1018e2308d4e80b702fc062403999b605cc0624009815a354400484051a9d002605880391ab201f463b805b0012352c0c08d55034e02b46a8806f00be03246a680070292068403a8d4f1a8e2e0402c83a30d96355c04b822f046234dc04d8d4880b735540d380cd017e032c6a98cb31a9201c414e81a102921e4a01cc0f300b632cc66d8173017e00246a58295030202b46a8806f0176353c02c83a31dee14ec6ab862d09ca08bc01c862680b703246a68063007f2d546a940098186353400483b118ed002666d80c31a9a113c6aa80ad1aa202ec02f80091ab2016c16a8cb300e60f7c2c580e91a25002666d80c31a9a00fc6aa81a300be02c420982db1a8e069c0568d51051e002414d807300e2344c0da8cb30e4e0f7c26f4009815a35446a385651a9a017c6a4811b045e34dc34e8681001227d41af411b9a9a355c1cc8d4e81873554058807d18ee353c06183a31aad030e0d1805f08260b6c6a3822f046234dc6a480c31daa3562061c1d7015a354466d805f0aca13e40618cb28233137422a8682822f12641eb40f380fa31da05ec05f0286019c02383971a9902b61de80bd016202b407140bd9aa231dc1d080e300be1f8a01ccd3704c2352401c8d570746353a01cc0b119b600e405d8231085631dc1ec80bd0d7103b625b838480ff336c5d986470c5a0f8403f40e39a9a03261cb8d4e815b0d9c02380ac8117336c05d805f06020cec0978cb3036e095404580c90cbd03562d28bb4818b2d5465940b9883602e205dc0bb01aa354c0968007018a34ac07184f303c603f44428cda81c7336c0628d2b0266376467a40d58752353405d805f025a0512064cd5100de1152062c13d19b502ee63b813f19b5017e02f80b19aa6018e1ce8d4e80bf035c06e8cb318ee02c402f806280fb0e946a7405f8c4a18b406e8c7701c234ac06b8cb301c635240518cdb02e6017c313807d1a6e09540ee8d468163037463b80e1028234aa048ce5906a502160ec86cc803b00740428a270b4205a400681fd01da0eb407940858b6e082c0fe801d04862b142f085fc80ef02ec5bf4041818a14ca00ec1fd0416155400e80410626288c52480c90dea021419f8b2f02321ee2020c1fd0162155435e8aff003a14642d085af09fa151410582550b6e143c0488147008212d42fe800d1612105c03b86030e4211d429b8391159501de18c877305f60b9c77980768083155435e801d028e02c404881fd15fe1464282854504aa143c06a85fb001a2c5c584827304de2b2c1c88db91a8a09146b3804108b2124c1e140d583fa045c06a801d0a0e15541058a490dea09f408c8b2e822f15540fe820b0b6e045c6e380d5001a26c208bc555022e003421a41178aaa082c06487b88163007428381fd0162003437a827d022e112400f41178a0e07845c48160816307f42a540779b1a35946a181d7008207b43338e5f05d23564115871a803b07f435e820b0b6e194c108801d00ee003418981170162151429085df0e16370c2be8a370c5e07d208bc1fd042216dc105801d00ee194c2aa80f3801a0b32055ca6312c901de2fe83f304fd00760fe82b500ee007405580b50236194c2aa80f3001a2cba079c5b7041607f41088615056a01dc00e80ab016a046c08b80f306f2194c53683d90bfa0fbc05582310572155435e82550b6e107459784690299046e10585b70c2209cc6e3401d822e03cc15d822903fa08c415a82b9055615542a286bd07b2095408d83d3003a01c425287ad00e2007c08e82f90bbe1d1c389812d029e10940e281a7068a1dc208dc6bd03fa08441bc811701e608c415c865314da155410583d904aa16dc08d8b2f001a17f41f9814d014e04820a6c229003e2bfc0e2812d0f71046e03b81fd04620ae43298555041616dc25c8dc7001a09cc1fa811b0a4606840a689b08237082c2db8dc7001a12e40fe86530aaa1d544d8411783fa194c2aa8117033e06540d1815308e5045e08b81fd07a601c40c386f4822f0ae405a8eec81e71af40a34077845208c42aa86bd00ee10646e740778b6e082c0fe821107d617f4133800d0d7a0fb403b82b505720de43298a6d01e616940f4802d0bb626c408b82f90236061a079c5b7041607f410883eb0bfa099c15c86bd04220fb403b837914da03cc0c3832f033e0922079c21107da01dc53680f307021562079c5b70b66)))) (q (q (ReplayFast.packedGroup 6 0x5e77e827e800b005c3718005003a012c01685d9087a16e401080250e8a077c30d864106de19840e581ff0ce200a436a8793045e0bfc11180a3014a037456f83bf0b0a06d401c88928053155c49883aa804b176402280608043005c37186f9004217ac3428161007e0182010c005003a00b42ec843d0b721904002800d087a06ec4ec85f30051005e00281fb005a009400b80210171005e0128017097600b41b286f90dd500a634282b900920242012c0050dc610f42f68a7d005e00940148061045e088c192402f8b4e17640198b4d005e079a019c0a50daa0182017c2f500c208bc2a040058dc6001200bc01d0b25001600b80bb000a012c4ec84c1174900160028017005a1be4025843d0b72196c2f684bb0d46072c26082790162011c21582c51a6a0eec63a4005803a003421e802f0bda06ec1018033069600140ae863100f100ce15c827f0f260182017c017001a007402586f5005e00b43a285390bb210f42dc89d9115e0d441784017803a012c2ab88d7001a00b437c801d0bb210f42dc80c3037617b43a280710066005c01b84ed0111030e00e804b005a03dc49880c281ef17642dc810f0e89030e006843d0bda042c0dd804700cd00ce00e802d0bb216e43a2810f005a1d1400e85d9001a10f42dc803300ce005c03840b9887a16e422480f6803b10f405c83830376012c2f984bb003a2e9205cc00d03fa1bd4016820b0e8a141422480f88097012c2f582e48097012c05c802d001a1d1428e86f5023d012e32d80b9005a1764006843d0b7217b425d874506d201c4254804b0a2901c6286861b002a0792016c5af005a28ac01689d90b2500b606182cf05a2044c038802d06ee16ac1bd85928227235c2c982cf001a0742061c2cf001a012a033c7930a9a019a05cc6130be61b9a058c5cb0a25029e6b48d77067634ba02dcb5b16ba17f2027c1970171006e07e801b024e25da00dc60b0dce37ec00d805b014e044c0278dd51516155455f837509fe0b042de80c30ae22acc2b788f50aa229ba027c0a70162182c6ea8555009e11e423e8a9d07c6157a089c0a70c161b9c6fe80e5935e11e44d340a7814e182c6fd85a303a502c6053860b1bf6168c0e9860b1baa1554053801b0dce3384058813b06ea120c54540a7814e182c6ea8555009f182c3738abf08fa11e4574804f1545029e6fe80a70c7a182c0538dfd00b613fc2878373003637542a280e503d6145c3768401131225ea072c60b1bf6167c072867f07e629ea072c2b90c161a141898dfb0b461c546fe83850a7a0ee406c826d026e09fa053c2c100b613fc28783730036182c6ea85451bf6167c38a8dfd05b21a4c1d3851703d62c8418982b90cfe175453d81c1026d02760728b9c80b7182c373871500b601ce575847d1581016e3058dfb0b46160438a8aa70c161c5437384791581013e30582ca8037006c3058dfb0b4a195438a895f00361c5441f871500362a9c00d8715117a006c38a8b010c1637ec2d1801b0e2a160433a804f15d62b742048a248037182c373801b00b637ec6ea85a3151616042bf842b024e0e7c11784db14f6238200dc60b00b637ec2d18073003615fc049c47d1539006e3058dd50aaa016c0498dfd0c161b9c6fd85a300b637542aa8073013a09b433a81d30bf613645ce801b0c9a37641c88d9308c633e204ec0930cea0e4426c8d93090612fa049ca6b0ade2a8a039c60b1bf6169432a85a30b0201ca02dc05b0896182c6fd85a50caa01ce04c860b1baa15541f18b2080b7182c6fd85a50caa016c039860b0dce252202dc05b00e7040c24388b080b7182c6fd85a50caa11dc4aa404f9bfa013c02d810310d1016e02d8dfd134d016e3058dfb0b4637f42bf899d0ad6273a027cdfd0c1637ec2d286551229006e3058dfd00b60d52003c0070bea0c4c0e585fb0b021104221801b031e02740f7401b8626072c2fa85fb09e2045405381ee800f19d408e81210bea0c4c1e886170036072c2fd812f09e203841e7811503260654049800705f20c4c0068073009e1aea049c5f50bf60c4c08a800d000e3bcc23d8bdf17920df43188131043a24c46cd8d1f1b2a0c1467f8da30b9a044c0498138826306ac039412f862617d40e5800d035d04862fa83130c2e0f4416b8197039604745aa8a20823b17ec0f1401b8546006c06f8a0282370eb424083c1040a142207fc0fd018903ce07987b10f8e06b43e440f38352187c42240e98aaa2382072c0270042128400940018ba60afc2aa80010bd637ea071c1d90bbd032632d85f305c902b630480ac811f009c04740c580be2592022c0450591030e21b8327170d02fe0f58530803b07f400e8386817b07643a040bb843a0f92058c839091a2a8a056c60b0bb9026e584831d14c9025e3e688cf01fe23c2049c3911591022e64583a51b6101fe39e83910f7501f65c882b080e735dc1d28c7880c7011c06c806680bf010c245893c8087010c4aa86f916c5010e272804280b71efc0a4405182aa3b5a01fc195039100e600486ef049900260048d2b0072353c05e80f28073353c67a84651a9e02b46a88361080a33d401c805b072600fc2958146807f353c0568d5106c2101401c803f0c8e23441e4855b1ab100fe0568d511a9e33d401c805b06c210141c980f319b6039c02c806f0176017c088813100a22fbc1738d551a26) (q (ReplayFast.packedGroup 6 0x1e4386868f00ea03f400f820501c501d607e80b1098101c608d86f9003d0016002802f805e007a002c01f000a046a00fc48b09d201d40fe8387003e003c048401f955a13a403a801f0d7a01c431b833080eb016c551402d805a139c5a14071947e0c744fe405f8d1e239444185111dc602e202dc05b0ad2030c03d80790e1a241402f800502022aa202fc56902d5016e28789b480a3091c012404d8206194201bc4b9006d004e1c2804d00260a62027c609081e03b42a740198032165a01bc0190e7d007e0fe801e805f00dc102802e806f007c2bb802e803f00bc298801f005e0e1c2458091001e2cd2019c4b5004900be03d802f009e2712017c07b099e00bc03d8450805f235c470807b16921834189802f00f60c4422b8033138e0b042e2881d1c1607ac2198075098100ce00c84570c1a0c4c017807b062200cc01b859b0956009402d874113161c3434786a100a2160406a405b803200bc0198313006e12ac01284b90e7e056c03d897502aa2e3201bc07b017900ce22b807b10c622dc16087410e1a1c2c6e180190d4216fc18984ab10ee009437b8a05064206e42b1849a805f01ec188895a805b0b0418f862080530c7c346868f1b861acc387815706810096014802515c600bc07e894f005a0b8456e402d805a2d7c57285c711562b644db8a13099213fc18d80f1033a0cf43928ab308be1812017c0bb00590096012848b15290096509805b005e01ec03c870d0d1e3b8c1618569004a2b945278713084a1c343508b851dd60dac414402f81fa253c455802f006629a4019802d098208240fb878d089900ce102864a805f01c403c8713004a293450680f115c900b656880fd129e284c1618025149e22ac0d68ae5094e0c74091832d0d66188455981030d4207ac2638a951052199411e825f11ae23ec4048383011100a65278025965200a401b8025005e017c25e801b15c62b9401681d9141a22a40198b0b038603ec415402580362b8c017800f098207ac57285bf005a0764012402f805e2b4202fc02d00362b8c5728085063200bc568860d02c100be00d8ae3005e11fc55940378036030c571402f80362b8c07e805f005a00dc002802f00362b8c57285bf005a076405f8024806f006c01b8ae28067006c571802d03b22834161803280eb166c2c0402d803600b4571807180f62b62016c01b15c6016c4db88ab08ae0b04077802d1529016e07e894e809f0b9c00f401998220e8c60f801917e616542da822b00e1006600c8bf3009e30441ce8c18809f03744f0401981f203d45fd857517e617dc2fc85f10b6a16e42dd804f183e13ec0ba84f501b203dc03a84bd17ce0064117805b177a09dc12b8096803316e4368846d0031013e07a80f901522fcc2fb85950b3a17e42f885b509f613d406c82d5009e0d4c60582a705f6115c3b940f9882a2fcc06e80f517f616dc2da842f021608bc2ab8bbd182208ac295800906860e5c07c410b983e0e8c60840f9981e0fc459f40f598220e941d180f5183d03de0a18b711822119400c40f584622c72077c0bf1039038e03c870d0d1e017c771862881ab27ec40840918916024205cc0b911b502c60f580b0818703f402f403b950e00ea05ec457098207ac40e8583138502c605888ca8177155417140b98ada28a2007c4b90416003a058cee30c8901e60ec874100f22d84071407980f200140ec8741121a02c40ec87410da502c603c888900f200140ec874103e207643a0845a8123124454e407981c617040ec8741160207643a089830b1d01c62cc85b70a850086010811880df00842b0406d804203d2035c02101dd01a60108b4e80c300840d2404b80422a32024c0210d55011601082ec807f0084749403980420c8a01bc489152900ce549802d115100be47c88f70ada2b5a016c103051900a62b48ae0804b00941028028804b177c386868f1dc621d401289f88053115c2ef870d0d1e3b8c508856b13d9009608182dd11223af200cc01916b5008607e8025004200b403d8029004200bc4e684570bbd00be010802f08ae1d02017c06b00da1e743b3803714f100b60148021017a1eba014c76301fa1c34350879b004b017c010c0250eea00a40108742805303f43a580290f2a1eac2b8802d0a361e62016c7530e7218d41e586b70cb237cc0d6816711cd00a63d585710051008601087ab00d601bc034802f00661e4439d8797005a1df431986df07fe05e43a7831501aa06c2016c7ab005e00cc3cb86090e7600843c8806b00de01a41728785087205dc0d3802c805f1ce401280210f5601ac0378069005e1e443bc8635035a195c0bb8df9086e10e4251877d0f0a12f4567402f80d601bc01786350cae37e432180210f1500be012877480431ebc012877500d601b401087390c6a195c34f830d0ec500863d58021004a01ac034802f0e661dbc30484b10eee1d643a4879b0d4e0f2c0bc86750ed500be3b1806b00da0c3435383cb0f56008401780390e9613543ca403980d601a439c81790cea1dea019c7a5004a00cc035806d0ec60c343ba403380de01b435283c50ad2159c3cf80330e9600e43b140338f5600cc3cc40398f321eac035806d033200de0f58a7e8067081c0cc402f8c121e52016c4b717622d142c08b55079e13dc0b1821280530b8c2aa8798804b006c3d5402182b619da00ec39d1a5d) (ReplayFast.packedGroup 6 0x54021800b0172000c026838901862194007842a809b028403b8043001602e405780270256000c051806b014a013406187f500ba02ac0188822809b10a404a400b8482219406b80a1014601ac0058077004e057c02680ba81a702b4243809e80ef038406c802b00ee219400a84ad00860e2400180d307ea02940158117018501de07080d900760904432403b808607cc01d402f80ee00bc10d401b803606ca012c01b0049026e00d809a800b146c002404f809e0012077c01b09dd0006000800481db006c31f40ad815a0012075c46b000903a62bd800481c7006c18b40d58dc20012065c01b0bb9032600d85e2818b006c0e640bd80360f4205dc01b020902de59e8004816b2cc400240b38036185a055c01b0d75027e00d850a812f0afc00240958a9e0012048cb5f0009023e00d8546811b0674002408b8d2e0012044c6e70009021e1718004810b006c6f1407f9baa001203dc609000901e62e9800480ef173c00240758036291a038c01b147d01be00d832e80d7006c19a40678036071a031c01b14bd01860b2800480b337ec002404780362952022c01b14cd01063fd8acc806b006c0e54021803611f452a4019800a0b8400280411b220e941d1839718fe367c6c382311ad6018c2aa822b045e0d2c0048d3d1b32008400c80c700c235ec15482a11b4235841d985350f7900660028d91074a31fc02083a31b3e1554115822f1a7a0e5c6c3834b1b32008405983610012075404e82311ad6011c60d80fd05ce00d46988045025602e42e8801905a60e2a022c0cb001233ec297817f055201ac6d040358012075402c814319f614bc67380e7055200f40228da10cde027a010c01b074a31fc020806705ce00840a186ad0a5d008600d806705ce10141d18d9f074a31fc1188d6b00120a1401a8d310196008467d852f08ca1b7419a819b1a35008600d840500b209d40108d7a80cf006c1d18d9f074a31fc1188d6b00120a1402080c70ce639dc6f280611af6019c69880cb01d605ec199406981860062033c035028633ec6738465022101861b0828500ce032c698814319f6018467340679c6e39dc20280eb00d2060467d81431a61018e1d183a518fe367c1188cbd1ad608bc69e822b001207542c8809f1649010600282e11b22006c0318d3100ce010401a83a507460e4463f8d9f011a1e4c118822f01c60a940794067800a018c01a80fd033a153c25b8d9100fe339a031cd91074a0e5c63f80631b0d00d601a8c7f027e339a01ac0351a6204f46734035800a006c033812d006a2f540e7819505f208ac15f4035800a019c173812d0a022fdc3c9822b046234f465e8009006a35aa033c005025a01bc0ce812900ce33ea037c01b025a072a033c13319cd003605a80a5016e104c006405f976a001202dcaad00be269c002805b00be0b8422e8649003628fc18f82ae80bf00145af8a9d08fa016a019c0fd0065016e02d80051546076c545405b8a1e26b4554405385c20012019c01b013200ca026c201079a0e6c43740438aaa001201dc371011d00de2b88ae8801b0d8c006401b80360012019c1cb00ee334a005c00b072e0ec4644400b990e0e946d44003800a17cc6ea800500161554001400b800a00dc2f98dfb0b4600cc34b84bb017217ec2aa8b9d0c9a136c0054037800a12ec074402f8aa60012001c003005e00142f98705006500be25b84bb005e08bc01b402f8976114c01784b70bf6019c01bc42b073d00ce33e81bb010e10ac00285f31baa219426d822f04621972017c1d304da12dc2bf842b008e0e7a012c1350d76022a007c0050c12153c5ef80ee800b003c01280f100090096076800f800a02e406a400d803e02ea002c03b005e03fc01b808900be003403a8155000a0132006c00f008600341058037006618e403a806f0112017c002860f009a02f401240378086082c01b807a801f2cbc02d856d012e0214007808900ea01e400285c900a6180c2ae80fd018a02ac04a405381221c7c392868f0d4210940388053018901c618a8207163e179c038407b80f6121c02f40b991ae03d406480b881eb0324444803a81e301d437c8097011201e40028581041e007a077c4f702b202fa076c01b0086006c00740e3997a35ac1308d3c81ab01ec23e8096817702ec02840a981aa02a41ab893081ab006c054842b0976041c1ab80d505ce151407780e30dc22e54558803101d903be054835701de035418f8afa81df297c2a48a5a81db2b042a48abe81c72d6431d843081ab02a42688357138a152426889ca8187007c05d826c815302a42a282e2815324c41c180a90a8a2a04226402582a2009205fc49909c500961348024817b134c01240bb89660092037c4450049015602a806e8137178c23c850a800b001404d40ab800a02aa05cc0050a5102c60028496812f00145654091800a2992044c00511890216002890a80f700145774079800a2c2203ac005145901c600289d280bf0014555400f800a00ec0078a7280b700145824043800a241a01dc005174900be0028a72803f10fc0124005800a009433a801e800b001407e8071005e01e43858dc30e1a1a3c00f807500860214293805f0075010e002802f00f21c34347807501fa1a8400f805b008601ec0f5825f007618a458988b8807700ec00f405f91fa07ac02f408580b6240203dc005005e))) (q (q (ReplayFast.packedGroup 5 0x4b4029822f046208ac2c08009004e02740df83f107ee051c028830917d20a040c2802b197e35b43f983431a7d00ae230840b158214d46758d711a02330c07380c10091009e1cb8ce11a7233dc6c480e703aa00f4231818d00aa0e3c560401b800a009400a805f0b461394159812d19f2364c231818d029608bc032822b1a761604671800903aa00f40738b6700aa193c1ae8359071602c42278d82802b06f40468085016a02744e48c7d0762360a009c025003222fc115800900ae08bc003814300ca004c00283a9073a006c03d808d037a017c2d18d8319f2338c69d8581013a039c01e81d5002a06241c2830f06ba0f6425c8d8f007213d41fe86c9017e0f1a00dc025073a014c45f822b0012001c0a1812d0036149430e80231abe33e41a78ce2803700941ce88bf04560024118800702860364096801b00460a440118cf91b2e338c6b482eb0316100c0154013804a001404580910bea2b6c00c88bf01b23764118822f04560be41778836800f001c0468034800f00d401d8007000a0244009807b032a05d425c8385004d004e029803b000e024400a80b3043e001403382d701be0364119801310c900ee0038003006a01ec05b8175017e030a003c0fd15b6020403d80590b3e001c07180e8800f2b6c03d80590b3e0384048808101d203bc003809b01fa026466f402580c2021c03f85a30be609b400b8024805f041c5ca843108220142012c0d5012e0324043806f004a03b400c402b819e01b2012c3b5073a36c2002c00500de010c03f80610b4201f46f88a81010e009408683570032008c05684210b51009602180610b4203ac540800500a6051c128802b004a021c03780d51b0235746bc856503f100ae002806f008601842d08df1052e0064011802581aa01fc05680c908ee027a011c39d1aed005600a806f004a026c0698088801f0e746c1400b801e002a00bc4790125002e05080a300d6005c00580dd0056008c01d81890112009e04d8025804a36b41cb8daa804b0ea41ce8da88047002c06e801900f6005c0688077014200ac013803b03120fe40af80230049005e061801700862a02012c8b108422252011c3cd073a05b200bc0a50056002c06e8003002e14f4068811707e9005e00580dd0006034406d81bb0b4601642fa83f9002e238200ac03b0481002e005804d00ee028400a8097015d0056017800b009a12b407e83af011e01dc05080270046049400a82410a7a02a421480010049005625683af002a00ec0548024802b00ac011801500f20c1c0b78302809b002c1d780b906e207cc120400b8016003e00a802b00460c1c03c8219011e0bea005c02b00ee) (ReplayFast.packedGroup 4 0x1407e801501ca006c1c88649157e2524566856f14de12e40148bbb1149006e046801501ca003c01a8acd063e01bc6bb4015800601ec02c85a304d9003e007807b011a016403a85a308f201c4008c00304d9003e022805300c6000400c8107008e003c05c8075172a0e4419b400f8036011a000c001001e023400880cb001e02e400a801d890e2ab200ac00f0172005400dc48700e1005600085790023008c000806e801f000420f8007000a014c007804f003a0ed41ce83b709d6365463e8231045635a400480570022029c1498d930306005414f85251b2d005601b804a8023008403a40018002003e1d4800e8003025c00988bf045600240008065045e08c4002808b0bd6001c00e839d019a015c048807905ce35a469d8285018e39dc2c88cb90696363c1fe803f0302060c0bf8d771b2633e4179819100d10006009809101fa000400888be8027001c30c80b9012200ca003c0070026001c0628007017a005401283970752006c00c4015800a0052012c12d000e0a7c0138025029608bc1158009005633dc69c8d7503aa042401ac47900b500ae0468007053e009c0028385084e006404d8022804f001c001826d0b46017c062401381220312003c007000a004c0708adb01021f8400a814b00360014012801500be168c0de808d0566)) (q (ReplayFast.packedGroup 3 0x22c2f98001003210ac3758005020e2e5454584a1001608642188009082a003402087f2801f112c2438005000602445b9400780060244002805300e500160098003800200640088495000e003c00a800300360c7c69680170856001407e801d153a24f45518a8b09ce00b42b880891afa07ac47785f50106374200ec011000a121c574856915d9006e00e8af0802b004400189bd090e269a001c001003200440838495001e02e40018ab1002a26bc23e89bc802b000400c8107172a005418f8af108fa2b3200ac0071a5a00c46be84e71575004603d80590b4600440298015011a2b0423c8aa6802b01ec029808d001e) (ReplayFast.packedGroup 1 0x400c8003011602442f9810708561bac0028b95000e00241c8801708fa364c2508af1098a002c00f802e8013003c00380030122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24364 : (runProg 6 (evenMask 217) (s24364,get4 s24364 0) p24364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h74 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s24364 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R Z5550 u93 93) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1986 7),(R Z6508 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z270,(R Z4982 u78 78),Z270,Z270⟩,⟨Z1129,(R Z5748 u117 117),Z1129,Z1129⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z6845 u28 28) u92 92),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3525⟩,⟨⟨Z458,(R (R Z5300 u56 56) u120 120),Z458,Z458⟩,⟨(R Z1392 u92 92),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u57 Z2518 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨(R u7 Z713 7),Z5433,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6232,Z1757,Z1757⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7740 u28 28) u92 92),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4870,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),(R (R Z5576 u93 93) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z2041 36),(R (R Z6564 u28 28) u92 92),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3333⟩,⟨⟨(R u71 Z320 71),(R Z5022 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5773 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6923,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3591⟩,⟨⟨Z538,(R Z5338 u93 93),Z538,Z538⟩,⟨Z1566,Z5996,Z1566,Z1566⟩,⟨(R Z2607 u118 118),Z7362,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3883⟩,⟨⟨(R u71 Z749 71),Z5465,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1825 36),Z6300,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2955 121),(R (R Z7762 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4700 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5615,Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z6644 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3413⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5808 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,(R (R Z6999 u28 28) u92 92),Z2404,Z2404⟩,Z3645⟩,⟨⟨(R u44 Z564 44),(R Z5381 u127 127),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6064 u28 28) u92 92),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u99 99),(R (R Z7529 u28 28) u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4240 u117 117)⟩,⟨⟨Z801,(R Z5493 u127 127),Z801,Z801⟩,⟨Z1879,Z6368,Z1879,Z1879⟩,(R u57 Z3020 57),(R (R (R Z4748 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4958 u78 78),Z141,Z141⟩,⟨Z1088,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1088,Z1088⟩,⟨(R u44 Z2194 44),(R Z6732 u74 74),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3470⟩,⟨⟨(R u71 Z369 71),Z5262,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1337 u74 74) u92 92),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R Z2452 u127 127),(R (R (R Z7129 u28 28) u74 74) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3752⟩,⟨⟨Z625,(R Z5411 u127 127),Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z6152 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2729 54),(R (R Z7647 u28 28) u92 92),(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z5514 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u54 Z1934 54),Z6444,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R Z3119 u92 92),(R Z4799 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4837 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5558 u93 93) u127 127),Z909,Z909⟩,⟨(R u7 Z1993 7),Z6532,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z295 u78 78),(R (R Z4987 u78 78) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5757 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2254 44),(R Z6849 u99 99),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3548⟩,⟨⟨Z493,(R (R Z5309 u117 117) u127 127),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5872 u56 56) u120 120) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R (R Z7297 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5437,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1761 u100 100),Z6248,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7745 u28 28) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2071,Z6580,Z2071,Z2071⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R Z5030 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,Z6927,Z2339,Z2339⟩,Z3596⟩,⟨⟨Z544,Z5345,Z544,Z544⟩,⟨Z1584,Z6020,Z1584,Z1584⟩,⟨(R Z2612 u118 118),(R Z7377 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩,(R Z3976 u78 78)⟩,⟨⟨Z770,Z5471,Z770,Z770⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6316,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u121 Z2959 121),(R Z7769 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4933 u78 78) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1049,(R Z5624 u127 127),Z1049,Z1049⟩,⟨(R u121 Z2125 121),Z6664,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425⟩,⟨⟨(R u7 Z341 7),(R (R Z5056 u78 78) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R Z5812 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2417,(R Z7051 u74 74),Z2417,Z2417⟩,Z3665⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R (R Z5387 u56 56) u120 120),(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨Z1640,Z6084,Z1640,Z1640⟩,⟨(R u36 Z2669 36),(R (R Z7578 u28 28) u92 92),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4263⟩,⟨⟨(R Z806 u78 78),(R Z5499 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1894,Z6392,Z1894,Z1894⟩,(R u57 Z3030 57),Z4777⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5652 u127 127),Z1105,Z1105⟩,⟨Z2228,(R Z6742 u74 74),Z2228,Z2228⟩,Z3489⟩,⟨⟨(R u1 Z392 1),(R Z5267 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R (R Z5840 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2463,(R (R (R Z7135 u28 28) u74 74) u92 92),Z2463,Z2463⟩,Z3763⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5417 u127 127),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u65 Z1694 65),Z6180,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R (R Z7690 u28 28) u92 92) u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4428⟩,⟨⟨Z859,(R Z5519 u93 93),Z859,Z859⟩,⟨Z1954,(R (R Z6456 u28 28) u92 92),Z1954,Z1954⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4810 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z5562 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2007 71),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R u7 Z304 7),(R Z5005 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5761,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6861,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3566⟩,⟨⟨Z517,Z5314,Z517,Z517⟩,⟨(R u126 Z1539 126),Z5968,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2561 54),(R Z7313 u99 99),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5442 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1773 36),Z6264,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2947 57),(R (R (R Z7749 u28 28) u92 92) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1015 84),(R (R Z5586 u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6600,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3376⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R Z5792 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u126 Z2377 126),Z6941,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3614⟩,⟨⟨Z548,(R Z5369 u117 117),Z548,Z548⟩,⟨(R (R Z1602 u93 93) u127 127),Z6036,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2620,(R (R Z7448 u28 28) u92 92),Z2620,Z2620⟩,(R Z4063 u78 78)⟩,⟨⟨Z779,(R Z5480 u127 127),Z779,Z779⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6332,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u121 Z2963 121),(R Z7780 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4734 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4944 u78 78),Z88,Z88⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5631 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6688,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u71 Z361 71),(R Z5218 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z5820 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2427,(R Z7063 u74 74),Z2427,Z2427⟩,Z3708⟩,⟨⟨Z599,Z5395,Z599,Z599⟩,⟨(R Z1653 u92 92),(R Z6108 u74 74),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u84 Z2696 84),(R (R Z7591 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4319⟩,⟨⟨(R Z810 u78 78),(R (R Z5505 u117 117) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1920 u117 117),(R (R Z6410 u28 28) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3047 121),Z4789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4968 u78 78) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5729 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z2239 u99 99) u108 108),Z6764,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3501⟩,⟨⟨(R u65 Z428 65),Z5275,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2489,(R Z7181 u99 99),Z2489,Z2489⟩,Z3789⟩,⟨⟨Z657,(R Z5423 u93 93),Z657,Z657⟩,⟨(R Z1706 u99 99),(R (R Z6194 u28 28) u92 92),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7696 u28 28) u92 92),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4452⟩,⟨⟨(R u84 Z892 84),(R (R Z5538 u93 93) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1963,Z6472,Z1963,Z1963⟩,(R u126 Z3200 126),(R Z4817 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2019 71),(R (R Z6550 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3322⟩,⟨⟨(R u7 Z316 7),(R Z5014 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5767 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R (R (R Z6891 u28 28) u74 74) u92 92),Z2295,Z2295⟩,Z3572⟩,⟨⟨Z523,(R Z5326 u127 127),Z523,Z523⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨Z2589,(R (R Z7353 u28 28) u92 92),Z2589,Z2589⟩,Z3875⟩,⟨⟨(R u71 Z742 71),Z5459,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1821 36),Z6284,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u121 Z2951 121),(R (R Z7754 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4891 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5609,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2095 57),Z6620,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R Z5798 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2388 126),(R (R (R Z6994 u28 28) u92 92) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3619⟩,⟨⟨(R u44 Z555 44),Z5375,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1606,Z6052,Z1606,Z1606⟩,⟨Z2643,(R (R Z7523 u28 28) u92 92),Z2643,Z2643⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩,⟨⟨Z784,Z5486,Z784,Z784⟩,⟨(R u36 Z1837 36),Z6356,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7802 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4951 u78 78) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5637 u127 127),Z1079,Z1079⟩,⟨(R Z2187 u74 74),Z6715,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3454⟩,⟨⟨(R u71 Z365 71),(R (R Z5231 u93 93) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5825 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2448 u127 127),(R Z7077 u74 74),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3735⟩,⟨⟨Z618,(R Z5402 u127 127),Z618,Z618⟩,⟨(R Z1657 u92 92),(R Z6128 u74 74),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u54 Z2720 54),(R (R Z7596 u28 28) u92 92),(R u54 Z2720 54),(R u54 Z2720 54)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5510 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,(R Z6424 u99 99),Z1924,Z1924⟩,(R u121 Z3060 121),Z4794⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),Z247,Z247⟩,⟨(R Z1125 u118 118),(R (R Z5740 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6839 u28 28) u92 92),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3519⟩,⟨⟨Z450,(R Z5288 u117 117),Z450,Z450⟩,⟨(R Z1388 u92 92),(R (R Z5860 u56 56) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2504,(R (R (R Z7250 u28 28) u92 92) u99 99),Z2504,Z2504⟩,Z3824⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5427 u93 93) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1744,(R Z6208 u99 99),Z1744,Z1744⟩,⟨Z2839,(R (R Z7735 u28 28) u92 92),Z2839,Z2839⟩,(R Z4467 u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z5543 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1976 u118 118),Z6492,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3206 126),(R Z4824 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5551 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1987 7),Z6512,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z289,(R Z4983 u78 78),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R (R Z6846 u28 28) u92 92),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3545⟩,⟨⟨Z459,(R (R Z5304 u56 56) u120 120),Z459,Z459⟩,⟨Z1393,(R Z5868 u127 127),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z7258 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837⟩,⟨⟨(R u7 Z714 7),Z5434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6236,Z1758,Z1758⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z7741 u28 28) u92 92) u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4604⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4873 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z999 84),(R (R Z5577 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z2048 36),(R (R Z6568 u28 28) u92 92),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3351⟩,⟨⟨(R u71 Z321 71),(R Z5023 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5776 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6924,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3593⟩,⟨⟨Z540,(R (R Z5339 u93 93) u127 127),Z540,Z540⟩,⟨Z1569,(R Z6004 u99 99),Z1569,Z1569⟩,⟨(R Z2608 u118 118),Z7364,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3884⟩,⟨⟨(R u71 Z751 71),Z5466,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6304,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u121 Z2956 121),(R (R Z7766 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4923 u78 78) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5616 u127 127),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R Z6648 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3415⟩,⟨⟨(R u7 Z338 7),(R (R Z5052 u78 78) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5809,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,(R (R Z7000 u28 28) u92 92),Z2407,Z2407⟩,Z3647⟩,⟨⟨Z577,Z5382,Z577,Z577⟩,⟨(R (R Z1630 u30 30) u64 64),Z6068,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2665 u99 99),(R (R Z7530 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨Z803,(R Z5495 u117 117),Z803,Z803⟩,⟨Z1885,Z6372,Z1885,Z1885⟩,(R u57 Z3021 57),(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4960 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u54 Z1089 54),(R (R Z5649 u117 117) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u44 Z2196 44),(R Z6733 u74 74),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3471⟩,⟨⟨(R u71 Z370 71),(R Z5264 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R Z5835 u56 56) u120 120),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨(R Z2453 u127 127),(R (R (R (R Z7130 u28 28) u74 74) u92 92) u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3754⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5412 u56 56) u117 117) u120 120),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),(R Z6168 u74 74),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2732,(R (R Z7650 u28 28) u92 92),Z2732,Z2732⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5515 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1937,Z6448,Z1937,Z1937⟩,(R (R Z3120 u92 92) u108 108),Z4800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4850,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5559 u93 93),Z915,Z915⟩,⟨(R u7 Z1995 7),(R (R Z6534 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3303 126)⟩,⟨⟨Z296,(R (R (R Z4988 u56 56) u78 78) u120 120),Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6854,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3550⟩,⟨⟨Z503,(R (R Z5310 u56 56) u120 120),Z503,Z503⟩,⟨(R (R Z1470 u30 30) u61 61),Z5956,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7299,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),(R Z5439 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1762 u100 100),Z6252,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7746 u28 28) u92 92),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z4639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1006 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6584,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,(R (R Z5786 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2342,(R (R Z6936 u28 28) u92 92),Z2342,Z2342⟩,Z3609⟩,⟨⟨Z545,(R (R Z5349 u56 56) u120 120),Z545,Z545⟩,⟨Z1585,Z6024,Z1585,Z1585⟩,⟨Z2613,(R (R Z7413 u28 28) u92 92),Z2613,Z2613⟩,(R Z3996 u93 93)⟩,⟨⟨Z771,(R Z5472 u127 127),Z771,Z771⟩,⟨(R u36 Z1830 36),Z6320,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u121 Z2960 121),Z7771,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4723 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),Z5625,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u7 Z342 7),Z5197,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),(R (R Z5814 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2418,(R (R (R Z7058 u28 28) u74 74) u92 92),Z2418,Z2418⟩,Z3668⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R Z5389 u127 127),(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨Z1641,Z6092,Z1641,Z1641⟩,⟨(R u36 Z2674 36),(R (R Z7588 u28 28) u92 92),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R (R Z4303 u56 56) u120 120)⟩,⟨⟨(R Z807 u78 78),(R (R Z5500 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1895,Z6400,Z1895,Z1895⟩,(R u57 Z3031 57),(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4964 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R (R Z5714 u56 56) u120 120),Z1107,Z1107⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6745 u74 74),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3491⟩,⟨⟨(R u1 Z398 1),Z5268,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R (R Z5844 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2472 44),(R (R (R Z7136 u28 28) u74 74) u92 92),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3780⟩,⟨⟨(R Z651 u93 93),(R Z5418 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z6184,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7692 u28 28) u92 92),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4431⟩,⟨⟨Z864,(R (R Z5520 u93 93) u127 127),Z864,Z864⟩,⟨Z1955,Z6460,Z1955,Z1955⟩,(R u126 Z3195 126),(R Z4812 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5563 u56 56) u93 93) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2012 71),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3319⟩,⟨⟨(R u7 Z305 7),(R Z5007 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z5762,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6864 u99 99),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3568⟩,⟨⟨Z518,Z5319,Z518,Z518⟩,⟨(R u126 Z1541 126),Z5972,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2567 54),(R (R Z7322 u28 28) u92 92),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3864⟩,⟨⟨(R u71 Z736 71),Z5455,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R Z6268 u99 99),Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7751 u28 28) u92 92) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4886 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5601,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6602 u99 99),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3378⟩,⟨⟨(R u71 Z330 71),(R Z5040 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5793 u56 56) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u126 Z2380 126),(R (R Z6961 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u44 Z550 44),(R (R Z5370 u56 56) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6040,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2623,(R (R Z7451 u28 28) u92 92),Z2623,Z2623⟩,(R Z4071 u78 78)⟩,⟨⟨Z780,Z5481,Z780,Z780⟩,⟨(R u36 Z1834 36),Z6340,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2964 121),(R Z7798 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4947 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5633,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2167,Z6708,Z2167,Z2167⟩,Z3445⟩,⟨⟨(R u71 Z362 71),(R (R Z5219 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u93 93),Z5821,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2428,(R (R (R Z7072 u28 28) u74 74) u92 92),Z2428,Z2428⟩,Z3713⟩,⟨⟨Z606,(R Z5396 u127 127),Z606,Z606⟩,⟨(R Z1654 u92 92),(R Z6112 u74 74),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u84 Z2701 84),(R (R Z7592 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨Z811,(R (R Z5506 u56 56) u120 120),Z811,Z811⟩,⟨(R Z1921 u117 117),(R (R Z6412 u28 28) u92 92),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3048 121),Z4790⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4969 u78 78) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R Z5731 u127 127),Z1116,Z1116⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6783 u28 28) u92 92),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3503⟩,⟨⟨(R u65 Z431 65),(R Z5281 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1379,(R Z5852 u127 127),Z1379,Z1379⟩,⟨Z2495,(R (R Z7192 u28 28) u92 92),Z2495,Z2495⟩,Z3806⟩,⟨⟨Z663,(R Z5424 u93 93),Z663,Z663⟩,⟨Z1712,(R (R Z6196 u28 28) u92 92),Z1712,Z1712⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7717 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4456 u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1968,Z6476,Z1968,Z1968⟩,(R u126 Z3202 126),(R Z4818 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4867 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),(R Z5570 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2023 71),(R (R Z6552 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3323⟩,⟨⟨(R u7 Z317 7),(R Z5016 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5770 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,(R (R Z6894 u74 74) u99 99),Z2308,Z2308⟩,Z3574⟩,⟨⟨Z525,(R Z5327 u93 93),Z525,Z525⟩,⟨Z1554,Z5988,Z1554,Z1554⟩,⟨Z2590,(R (R Z7357 u28 28) u92 92),Z2590,Z2590⟩,Z3880⟩,⟨⟨(R u71 Z745 71),(R Z5460 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1822 36),Z6288,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2952 121),(R (R Z7757 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4684 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4895 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5610,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u57 Z2100 57),Z6628,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3386⟩,⟨⟨Z334,(R (R Z5046 u78 78) u127 127),Z334,Z334⟩,⟨(R u84 Z1220 84),(R (R Z5799 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2391 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3620⟩,⟨⟨Z557,Z5377,Z557,Z557⟩,⟨Z1614,Z6056,Z1614,Z1614⟩,⟨Z2646,(R (R (R Z7524 u28 28) u92 92) u99 99),Z2646,Z2646⟩,(R (R Z4119 u78 78) u127 127)⟩,⟨⟨Z790,(R Z5487 u127 127),Z790,Z790⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6360,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7825 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4952 u78 78) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1080 54),(R (R Z5640 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6716,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z3456⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5828 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2449,(R (R (R Z7097 u28 28) u74 74) u92 92),Z2449,Z2449⟩,Z3737⟩,⟨⟨Z620,(R (R Z5405 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1658 u92 92),(R (R (R Z6130 u28 28) u74 74) u92 92),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u54 Z2722 54),(R Z7636 u99 99),(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4372 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5511 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,Z6428,Z1925,Z1925⟩,(R Z3069 u127 127),(R (R Z4796 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z4977 u78 78) u93 93),Z267,Z267⟩,⟨(R Z1126 u118 118),(R (R Z5744 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u44 Z2245 44),(R (R Z6840 u28 28) u92 92),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3521⟩,⟨⟨Z452,(R (R Z5289 u56 56) u120 120),Z452,Z452⟩,⟨(R Z1389 u92 92),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2506 u108 108),(R (R Z7252 u28 28) u92 92),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3825⟩,⟨⟨Z705,(R (R (R Z5428 u56 56) u93 93) u120 120),Z705,Z705⟩,⟨Z1746,Z6212,Z1746,Z1746⟩,⟨Z2840,(R (R Z7736 u28 28) u92 92),Z2840,Z2840⟩,(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z5545 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1977,(R (R Z6494 u28 28) u92 92),Z1977,Z1977⟩,(R u126 Z3209 126),(R (R Z4825 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4835 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R (R Z5555 u93 93) u117 117),Z907,Z907⟩,⟨(R u7 Z1990 7),Z6516,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z292,(R Z4984 u78 78),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2252 44),(R (R Z6847 u28 28) u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3546⟩,⟨⟨Z460,(R (R (R Z5307 u56 56) u117 117) u120 120),Z460,Z460⟩,⟨Z1461,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z7262,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),Z5435,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1759 u100 100),Z6240,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7742 u28 28) u92 92),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1000 84),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2054 u56 56),Z6572,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3352⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5778 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6925 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3594⟩,⟨⟨Z541,Z5342,Z541,Z541⟩,⟨Z1577,Z6008,Z1577,Z1577⟩,⟨Z2610,Z7369,Z2610,Z2610⟩,Z3886⟩,⟨⟨Z754,(R Z5469 u117 117),Z754,Z754⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6308,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u121 Z2957 121),(R (R Z7767 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4924 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5618,Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R Z6652 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5810 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2413,Z7008,Z2413,Z2413⟩,Z3649⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z5383,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6076 u99 99),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z7551 u99 99),Z2666,Z2666⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨Z804,(R (R Z5496 u56 56) u120 120),Z804,Z804⟩,⟨Z1888,(R Z6376 u99 99),Z1888,Z1888⟩,(R u57 Z3022 57),(R (R Z4750 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4961 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1103,(R (R Z5650 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u44 Z2198 44),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3472⟩,⟨⟨Z387,(R (R Z5265 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2454,(R (R (R Z7131 u28 28) u74 74) u92 92),Z2454,Z2454⟩,Z3756⟩,⟨⟨(R Z647 u78 78),(R (R Z5415 u56 56) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1678 1),Z6172,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2735,(R (R Z7651 u28 28) u92 92),Z2735,Z2735⟩,(R Z4416 u93 93)⟩,⟨⟨(R u65 Z854 65),(R (R Z5517 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u54 Z1940 54),Z6452,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z3121 u92 92) u108 108),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4856 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5560 u93 93),Z917,Z917⟩,⟨(R u7 Z1996 7),(R (R Z6536 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z297 u78 78),(R Z4989 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1143 7),Z5759,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6856 u99 99),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3563⟩,⟨⟨Z514,(R (R (R Z5311 u56 56) u120 120) u127 127),Z514,Z514⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5960 u74 74),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z7300 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),(R (R Z5440 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u100 100),(R (R Z6256 u28 28) u92 92),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2940 57),(R (R Z7747 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2078 u100 100),Z6592,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3373⟩,⟨⟨(R u71 Z327 71),(R Z5034 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R (R (R Z5787 u56 56) u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2344,Z6938,Z2344,Z2344⟩,Z3610⟩,⟨⟨Z546,Z5350,Z546,Z546⟩,⟨(R Z1600 u93 93),Z6028,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2614,(R (R Z7444 u28 28) u92 92),Z2614,Z2614⟩,Z4014⟩,⟨⟨Z774,Z5473,Z774,Z774⟩,⟨(R u36 Z1831 36),(R Z6324 u99 99),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2961 121),(R Z7777 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4724 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4937 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5626,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 Z2140 44),Z6680,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3428⟩,⟨⟨(R u7 Z343 7),(R Z5204 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2423,(R Z7060 u74 74),Z2423,Z2423⟩,Z3670⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5390,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1646,Z6100,Z1646,Z1646⟩,⟨(R u36 Z2680 36),(R (R Z7589 u28 28) u92 92),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4305⟩,⟨⟨(R Z808 u78 78),(R Z5502 u127 127),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1897,Z6404,Z1897,Z1897⟩,(R u57 Z3032 57),Z4782⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4965 u78 78) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5717,Z1108,Z1108⟩,⟨(R (R Z2237 u99 99) u108 108),Z6748,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3498⟩,⟨⟨(R u65 Z424 65),(R Z5273 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1361,Z1361⟩,⟨Z2482,(R Z7144 u74 74),Z2482,Z2482⟩,Z3783⟩,⟨⟨Z653,(R Z5421 u93 93),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6188,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7694 u28 28) u92 92),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4440⟩,⟨⟨(R Z887 u20 20),(R Z5534 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1957,Z6464,Z1957,Z1957⟩,(R u126 Z3198 126),(R Z4813 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R Z5564 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2013 71),(R (R Z6546 u28 28) u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3320⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R (R Z5765 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6867 u99 99),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3569⟩,⟨⟨Z519,(R (R Z5324 u56 56) u120 120),Z519,Z519⟩,⟨(R u126 Z1544 126),Z5976,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u54 Z2579 54),(R Z7325 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3866⟩,⟨⟨(R u71 Z739 71),Z5456,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1819 36),Z6272,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2949 121),(R (R (R Z7752 u28 28) u92 92) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4663 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4887,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5605 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2083,(R Z6604 u99 99),Z2083,Z2083⟩,Z3382⟩,⟨⟨(R u71 Z331 71),(R (R Z5041 u78 78) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),(R Z5795 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2382 126),Z6976,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨Z551,Z5373,Z551,Z551⟩,⟨(R Z1604 u127 127),Z6044,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2632,Z7481,Z2632,Z2632⟩,(R Z4072 u78 78)⟩,⟨⟨Z782,Z5483,Z782,Z782⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6348,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7800 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4737 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4949 u56 56) u78 78) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R (R Z5635 u56 56) u120 120),Z1076,Z1076⟩,⟨(R (R Z2185 u74 74) u108 108),Z6712,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z3446⟩,⟨⟨(R u71 Z363 71),(R Z5224 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1296,(R Z5822 u127 127),Z1296,Z1296⟩,⟨Z2432,(R Z7074 u74 74),Z2432,Z2432⟩,Z3732⟩,⟨⟨Z609,(R (R Z5400 u56 56) u120 120),Z609,Z609⟩,⟨(R Z1655 u92 92),(R Z6120 u74 74),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2707 84),(R (R Z7594 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4364⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1922 u117 117),Z6416,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z3058 121),Z4791⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4971 u78 78) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R Z5735 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z2241 u99 99),Z6788,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3505⟩,⟨⟨(R Z436 u74 74),(R (R Z5282 u56 56) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1384,(R (R Z5854 u56 56) u120 120),Z1384,Z1384⟩,⟨(R Z2501 u108 108),(R (R Z7217 u28 28) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3818⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5425 u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u36 Z1726 36),Z6200,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2825,(R (R Z7733 u28 28) u92 92),Z2825,Z2825⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨Z895,(R (R Z5541 u93 93) u127 127),Z895,Z895⟩,⟨(R Z1974 u118 118),Z6484,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3203 126),(R (R Z4822 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R (R Z5571 u93 93) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2024 u99 99),(R (R Z6560 u28 28) u92 92),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3325⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,Z6920,Z2310,Z2310⟩,Z3575⟩,⟨⟨Z529,(R Z5330 u93 93),Z529,Z529⟩,⟨Z1557,(R (R Z5990 u28 28) u92 92),Z1557,Z1557⟩,⟨Z2596,(R (R Z7359 u28 28) u92 92),Z2596,Z2596⟩,Z3881⟩,⟨⟨(R u71 Z746 71),(R (R Z5461 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6292,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u121 Z2953 121),(R (R Z7760 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5613 u117 117),Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z6632 u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3388⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),Z5800,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,(R (R Z6996 u28 28) u92 92),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u44 Z559 44),(R (R Z5379 u56 56) u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6060,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2660 u99 99),(R (R Z7526 u28 28) u92 92),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z4204⟩,⟨⟨Z791,(R (R Z5491 u56 56) u120 120),Z791,Z791⟩,⟨Z1871,(R (R Z6362 u28 28) u92 92),Z1871,Z1871⟩,Z3018,(R Z4744 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4953 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5642 u127 127),Z1082,Z1082⟩,⟨Z2189,(R (R Z6721 u28 28) u92 92),Z2189,Z2189⟩,Z3458⟩,⟨⟨(R u71 Z367 71),Z5240,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5829 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2450 u127 127),(R (R (R Z7118 u28 28) u74 74) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3739⟩,⟨⟨Z621,(R Z5407 u127 127),Z621,Z621⟩,⟨Z1659,(R (R (R Z6132 u28 28) u74 74) u92 92),Z1659,Z1659⟩,⟨(R u54 Z2723 54),(R (R Z7643 u28 28) u92 92),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4390 u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5512 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z6432,Z1928,Z1928⟩,Z3071,Z4797⟩⟩,⟨⟨⟨Z268,(R (R (R Z4978 u78 78) u93 93) u127 127),Z268,Z268⟩,⟨(R Z1127 u118 118),(R Z5746 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R (R Z6841 u28 28) u92 92) u99 99),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3522⟩,⟨⟨Z453,(R (R Z5295 u56 56) u120 120),Z453,Z453⟩,⟨(R Z1390 u92 92),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2507,(R (R Z7254 u28 28) u92 92),Z2507,Z2507⟩,Z3830⟩,⟨⟨(R u7 Z707 7),(R Z5429 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,Z6216,Z1755,Z1755⟩,⟨(R Z2848 u56 56),(R (R Z7738 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4587 u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1981 7),(R (R Z6496 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R Z3210 u118 118) 126),Z4828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4836,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R (R Z5556 u56 56) u93 93) u120 120),Z908,Z908⟩,⟨(R u7 Z1992 7),Z6524,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z294 u78 78),(R Z4986 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),Z5754,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6848,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3547⟩,⟨⟨Z462,(R Z5308 u117 117),Z462,Z462⟩,⟨Z1464,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1464,Z1464⟩,⟨(R u121 Z2542 121),(R Z7265 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3841⟩,⟨⟨(R u7 Z719 7),Z5436,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1760 u100 100),Z6244,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7743 u28 28) u92 92),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4875 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2058,(R Z6576 u99 99),Z2058,Z2058⟩,Z3353⟩,⟨⟨(R u71 Z324 71),(R Z5029 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2334,Z6926,Z2334,Z2334⟩,Z3595⟩,⟨⟨Z543,Z5344,Z543,Z543⟩,⟨Z1578,Z6012,Z1578,Z1578⟩,⟨(R Z2611 u118 118),(R Z7370 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z3898 u78 78)⟩,⟨⟨Z758,(R (R Z5470 u56 56) u120 120),Z758,Z758⟩,⟨(R u36 Z1828 36),(R (R Z6312 u28 28) u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2958 121),(R (R Z7768 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4930 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R (R Z5622 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u121 Z2123 121),Z6656,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424⟩,⟨⟨(R u7 Z340 7),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2415,(R (R (R Z7043 u28 28) u74 74) u92 92),Z2415,Z2415⟩,Z3663⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z5384,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1634,Z6080,Z1634,Z1634⟩,⟨Z2668,(R (R Z7568 u28 28) u92 92),Z2668,Z2668⟩,(R Z4252 u127 127)⟩,⟨⟨(R Z805 u78 78),(R Z5498 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1893,Z6380,Z1893,Z1893⟩,(R u57 Z3029 57),Z4771⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4962 u78 78) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1104,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1104,Z1104⟩,⟨Z2207,(R (R Z6741 u74 74) u99 99),Z2207,Z2207⟩,Z3488⟩,⟨⟨(R u1 Z389 1),Z5266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5837 u127 127),Z1341,Z1341⟩,⟨(R u44 Z2461 44),(R (R (R Z7132 u28 28) u74 74) u92 92),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3757⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5416 u56 56) u120 120) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z6176,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),(R Z7672 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R (R Z6454 u28 28) u92 92),Z1951,Z1951⟩,(R (R Z3123 u92 92) u108 108),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z5561 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z6538 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z303 7),(R (R Z4990 u78 78) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1145 7),(R Z5760 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2258 44),Z6858,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3564⟩,⟨⟨Z515,(R Z5313 u93 93),Z515,Z515⟩,⟨(R (R Z1472 u30 30) u61 61),Z5964,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,Z7302,Z2560,Z2560⟩,Z3860⟩,⟨⟨(R u7 Z725 7),Z5441,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1768 36),Z6260,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2941 57),(R (R (R Z7748 u28 28) u92 92) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4882 u127 127),Z35,Z35⟩,⟨(R u84 Z1012 84),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6596,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3375⟩,⟨⟨(R u71 Z328 71),(R Z5037 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5788 u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2346,(R Z6939 u99 99),Z2346,Z2346⟩,Z3613⟩,⟨⟨Z547,(R Z5351 u127 127),Z547,Z547⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6032 u74 74),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2619,(R (R (R Z7446 u28 28) u92 92) u99 99),Z2619,Z2619⟩,(R Z4061 u78 78)⟩,⟨⟨Z777,(R (R Z5478 u56 56) u120 120),Z777,Z777⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6328,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u121 Z2962 121),(R Z7779 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4942 u78 78),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5629 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u44 Z2151 44),Z6684,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3430⟩,⟨⟨(R u7 Z344 7),Z5206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5819 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2425,(R (R Z7061 u74 74) u99 99),Z2425,Z2425⟩,Z3689⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R Z5394 u56 56) u120 120),(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨Z1652,(R Z6104 u74 74),Z1652,Z1652⟩,⟨Z2694,(R (R (R Z7590 u28 28) u92 92) u99 99),Z2694,Z2694⟩,(R Z4311 u127 127)⟩,⟨⟨Z809,(R (R (R Z5503 u56 56) u117 117) u120 120),Z809,Z809⟩,⟨Z1919,Z6408,Z1919,Z1919⟩,(R u121 Z3046 121),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4966 u78 78) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R (R Z5722 u56 56) u120 120),Z1110,Z1110⟩,⟨(R Z2238 u108 108),(R (R Z6754 u28 28) u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R (R Z5274 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5850 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2488,(R (R Z7178 u28 28) u92 92),Z2488,Z2488⟩,Z3787⟩,⟨⟨Z654,(R Z5422 u93 93),Z654,Z654⟩,⟨(R u65 Z1704 65),Z6192,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7695 u28 28) u92 92),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4443⟩,⟨⟨(R u84 Z891 84),(R Z5537 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1961,(R Z6468 u99 99),Z1961,Z1961⟩,(R u126 Z3199 126),(R Z4816 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4865 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R (R Z5565 u93 93) u127 127),Z943,Z943⟩,⟨(R u71 Z2018 71),(R (R Z6548 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3321⟩,⟨⟨(R u7 Z314 7),(R Z5013 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),Z5766,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2265 44),Z6876,(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3570⟩,⟨⟨Z522,Z5325,Z522,Z522⟩,⟨(R (R Z1547 u78 78) u93 93),Z5980,(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2584 u58 58),(R Z7336 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3868⟩,⟨⟨(R u71 Z740 71),Z5458,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6276,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u121 Z2950 121),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4888 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5608,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2089 57),Z6612,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨(R u71 Z332 71),(R (R Z5043 u78 78) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5796,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2386 126),(R (R Z6993 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3618⟩,⟨⟨(R u44 Z553 44),Z5374,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6048,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2634,(R (R Z7491 u28 28) u92 92),Z2634,Z2634⟩,(R Z4092 u78 78)⟩,⟨⟨Z783,(R (R Z5485 u56 56) u120 120),Z783,Z783⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6352,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7801 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4738 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4950 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5636,Z1077,Z1077⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6713 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z5227 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5824 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2434,(R (R Z7075 u74 74) u99 99),Z2434,Z2434⟩,Z3733⟩,⟨⟨Z615,Z5401,Z615,Z615⟩,⟨Z1656,(R Z6124 u74 74),Z1656,Z1656⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z7595 u28 28) u92 92),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4369 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5508 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u117 117),Z6420,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3059 121),Z4792⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4973 u78 78) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5739 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z2243 44),(R (R Z6808 u28 28) u92 92),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3517⟩,⟨⟨Z446,Z5286,Z446,Z446⟩,⟨Z1387,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1387,Z1387⟩,⟨(R Z2503 u108 108),(R (R Z7249 u28 28) u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3823⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5426 u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1743,Z6204,Z1743,Z1743⟩,⟨Z2836,(R (R (R Z7734 u28 28) u92 92) u99 99),Z2836,Z2836⟩,Z4464⟩,⟨⟨Z897,(R Z5542 u93 93),Z897,Z897⟩,⟨(R Z1975 u118 118),Z6488,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3205 126),(R (R (R Z4823 u56 56) u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R (R Z5574 u56 56) u93 93) u120 120),Z969,Z969⟩,⟨Z2030,(R (R Z6562 u28 28) u92 92),Z2030,Z2030⟩,Z3326⟩,⟨⟨(R u71 Z319 71),(R (R Z5020 u78 78) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6922 u28 28) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3589⟩,⟨⟨Z535,(R (R (R Z5337 u56 56) u93 93) u120 120),Z535,Z535⟩,⟨Z1560,(R (R Z5992 u28 28) u92 92),Z1560,Z1560⟩,⟨Z2602,(R (R Z7360 u28 28) u92 92),Z2602,Z2602⟩,Z3882⟩,⟨⟨(R u71 Z748 71),(R Z5463 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1824 36),Z6296,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u121 Z2954 121),(R (R Z7761 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4699 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4901 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5614 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u121 Z2115 121),(R Z6636 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3412⟩,⟨⟨(R u7 Z336 7),(R (R Z5050 u78 78) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1232 u120 120),(R (R Z5804 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,(R (R Z6998 u28 28) u92 92),Z2402,Z2402⟩,Z3644⟩,⟨⟨(R u44 Z561 44),Z5380,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6062 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,(R (R Z7528 u28 28) u92 92),Z2661,Z2661⟩,Z4236⟩,⟨⟨Z794,Z5492,Z794,Z794⟩,⟨Z1876,(R (R Z6364 u28 28) u92 92),Z1876,Z1876⟩,(R u57 Z3019 57),(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4956 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z5644 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u44 Z2190 44),(R Z6731 u74 74),(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3469⟩,⟨⟨(R u71 Z368 71),(R (R Z5244 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1336 u92 92),(R Z5831 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2451 u127 127),(R (R (R Z7128 u28 28) u74 74) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3741⟩,⟨⟨Z623,(R (R Z5409 u56 56) u120 120),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z6136 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2726 54),(R (R (R Z7645 u28 28) u92 92) u99 99),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z5513 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,Z6440,Z1931,Z1931⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4798 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z4981 u78 78),Z269,Z269⟩,⟨(R Z1128 u118 118),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z2248 44),(R (R Z6843 u28 28) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3524⟩,⟨⟨Z456,(R Z5299 u117 117),Z456,Z456⟩,⟨(R Z1391 u92 92),(R (R Z5866 u56 56) u120 120),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u57 Z2509 57),(R (R Z7255 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨(R u7 Z710 7),(R (R Z5430 u93 93) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,Z6224,Z1756,Z1756⟩,⟨(R Z2849 u56 56),(R (R Z7739 u28 28) u92 92),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4595⟩,⟨⟨(R u84 Z904 84),(R Z5549 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1984 7),Z6500,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3231,Z4829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24364 ok24364)
