import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858311258202) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 112162401255478) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077637) (lf 1035951068054077536) (lf 15638077637) (lf 15638077637)) (node (lf 7986798679) (lf 828755799051681800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187977) (lf 1035933476740448320) (lf 1187977) (lf 1187977)) (node (lf 97318390292621) (lf 963869284760207412) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 138001058529300) (lf 14430150867) (lf 14430150867)) (node (lf 3326223) (lf 828755799856988180) (lf 3326223) (lf 3326223))) (node (node (lf 5570224147) (lf 10469212184) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 954868679756480570) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 1103489671851704356) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342661) (lf 936838893184614436) (lf 3342661) (lf 3342661))) (node (node (lf 120407060603027) (lf 126452293746712) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819284142) (lf 1117009269511618644) (lf 12819284142) (lf 12819284142)) (node (lf 1108016365720846502) (lf 138003608961118) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 85770966892555) (lf 1071967774337515594) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1597573) (lf 981883680853491723) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 125358688272470) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 1130485978969063432) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016057) (lf 6493920523659648335884) (lf 16712016057) (lf 16712016057))) (node (node (lf 95118293049477) (lf 125358553751636) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 954863182198292534) (lf 7449468971) (lf 7449468971)) (node (lf 14832803989) (lf 134702523662358) (lf 14832803989) (lf 14832803989)) (node (lf 3293467) (lf 7010456384819777716246) (lf 3293467) (lf 3293467))) (node (node (lf 29138736029701) (lf 12080021528) (lf 29138736029701) (lf 29138736029701)) (node (lf 7010591510958326464662) (lf 116556688949306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269340878) (lf 137999849930790) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375445) (lf 127555698163816) (lf 3375445) (lf 3375445))) (node (node (lf 121506840682645) (lf 98966515908636) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557105825) (lf 136353133084792) (lf 106115557105825) (lf 106115557105825)) (node (lf 16040902862) (lf 1130517868833275972) (lf 16040902862) (lf 16040902862)) (lf 9328607256))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 1026920782678638644) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 1720444884563509310) (lf 87970326036492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1187975) (lf 1117012563415990362) (lf 1187975) (lf 1187975)) (node (lf 4362477585) (lf 125358017265718) (lf 4362477585) (lf 4362477585)) (node (lf 1843415) (lf 138001058578458) (lf 1843415) (lf 1843415)) (node (lf 3260715) (lf 828755799991205910) (lf 3260715) (lf 3260715))) (node (node (lf 954862087049461892) (lf 1008911876090232856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 15301853242) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101206689) (lf 1130517867088445482) (lf 15101206689) (lf 15101206689)) (node (lf 3293535) (lf 909828290939273254) (lf 3293535) (lf 3293535))) (node (node (lf 106113677893777) (lf 105563585773596) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161584323) (lf 1026940576169934934) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 1103509465611436106) (lf 974931) (lf 974931)) (lf 9329164312))) (node (node (node (lf 7231862348606289805445) (lf 123154362794042) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936280432230564) (lf 981896881033134132) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 16040845519) (lf 1130500272888872972) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 765699907515662356) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 8486484158687564480566) (lf 12282405043) (lf 12282405043)) (node (lf 9224371956933029675162) (lf 138001461280830) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506491) (lf 87971265560602) (lf 3506491) (lf 3506491))) (node (node (lf 13745439023113) (lf 125358687567896) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 963875881829974080) (lf 35738356211743) (lf 35738356211743)) (node (lf 1099004218327990436) (lf 1103503966308384816) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408249) (lf 936849889374634032) (lf 3408249) (lf 3408249))) (node (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1026943874973302874) (lf 15369609413) (lf 15369609413)) (node (lf 1859795) (lf 720658412878348296) (lf 1859795) (lf 1859795)) (lf 10469212171)))) (node (node (node (node (lf 548871) (lf 136350985707640) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 100067101884470) (lf 15369347237) (lf 15369347237)) (node (lf 15637979273) (lf 1117019166726881382) (lf 15637979273) (lf 15637979273)) (node (lf 16712130775) (lf 936849886690279432) (lf 16712130775) (lf 16712130775))) (node (node (lf 352267) (lf 1116998269764829248) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 9150566944242804670516) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 1103496267847827476) (lf 14698602707) (lf 14698602707)) (node (lf 3227927) (lf 882806691967041556) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 116559775957016) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 12885426234) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451359) (lf 1130525563267301412) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260743) (lf 882796797167697958) (lf 3260743) (lf 3260743))) (node (node (lf 119857170497674) (lf 112161730035740) (lf 119857170497674) (lf 119857170497674)) (node (lf 175926223028272) (lf 14362968150) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257893) (lf 138004682702958) (lf 15638257893) (lf 15638257893)) (node (lf 117656804573195) (lf 1044957171689521246) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1597575) (lf 1116991672695062580) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 1117012565899018330) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 1130493675550572552) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056413) (lf 666609715362562060) (lf 2056413) (lf 2056413))) (node (node (lf 6346382602072256233604) (lf 116557293273172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 12214288438) (lf 11879702699) (lf 11879702699)) (node (lf 52232641470535) (lf 137998776188950) (lf 52232641470535) (lf 52232641470535)) (node (lf 3490077) (lf 792721505414152214) (lf 3490077) (lf 3490077))) (node (node (lf 46732801122309) (lf 864791188308672536) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651826838) (lf 1117010363385823290) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623114846) (lf 1130525563401519142) (lf 23623114846) (lf 23623114846)) (node (lf 3539285) (lf 122056528871494) (lf 3539285) (lf 3539285))) (node (node (lf 6936696433977169445004) (lf 7822239228152575868956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197630113) (lf 1026940576035717204) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407076245678) (lf 1130534361507938372) (lf 131407076245678) (lf 131407076245678)) (lf 116557561364504))) (node (node (node (lf 4630683653) (lf 1116992772475125814) (lf 4630683653) (lf 4630683653)) (node (lf 15637733513) (lf 954862082686664756) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 1103509461182251016) (lf 7449747535) (lf 7449747535)) (node (lf 141303889002688) (lf 747674508655378444) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695883) (lf 15033171979) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 8265096208204882935862) (lf 12953460911) (lf 12953460911)) (node (lf 2040021) (lf 1130517866014703642) (lf 2040021) (lf 2040021)) (node (lf 3309873) (lf 101165136658454) (lf 3309873) (lf 3309873))) (node (node (lf 47830433718291) (lf 116561923440664) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814563866) (lf 136347898544186) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 1130534359763107882) (lf 1859683) (lf 1859683)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993))) (node (node (lf 105563922071696) (lf 112160656048156) (lf 105563922071696) (lf 105563922071696)) (node (lf 1017928978064244931) (lf 1026943874704867414) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 2023669) (lf 1103509466014089296) (lf 2023669) (lf 2023669)) (lf 810733703893778460))) (node (node (node (lf 319495) (lf 1105978) (lf 319495) (lf 319495)) (node (lf 1044936280432214152) (lf 112162266660916) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027448525) (lf 137998105100300) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 882793497827508244) (lf 3260681) (lf 3260681))) (node (node (lf 10805715081) (lf 16644137080) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 134704134357072) (lf 14832853205) (lf 14832853205)) (node (lf 3277119) (lf 8560054946807259938842) (lf 3277119) (lf 3277119))) (node (node (lf 153933305774088) (lf 125358956036120) (lf 153933305774088) (lf 153933305774088)) (node (lf 34638576148527) (lf 1026943873228472384) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029942616103) (lf 1103512762401538096) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506553) (lf 882809992917844030) (lf 3506553) (lf 3506553))) (node (node (lf 12013854883) (lf 15302098972) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1117018066544164954) (lf 15369543813) (lf 15369543813)) (node (lf 2040053) (lf 747685508200841224) (lf 2040053) (lf 2040053)) (lf 98967590330420)))) (node (node (node (node (lf 286739) (lf 98965106671668) (lf 286739) (lf 286739)) (node (lf 99517413499013) (lf 136350985551930) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908873) (lf 136354743697528) (lf 1908873) (lf 1908873)) (node (lf 16577650871) (lf 936823494653034504) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400971) (lf 117661435486294) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 1008905281033994292) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3375385) (lf 1044936278552674324) (lf 3375385) (lf 3375385))) (node (node (lf 12013756563) (lf 1409048) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 119860458373178) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 1130496976098770982) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195211) (lf 101166479573034) (lf 3195211) (lf 3195211))) (node (node (lf 156132597514252) (lf 6715425576528734748700) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691389105) (lf 119860458668122) (lf 106115691389105) (lf 106115691389105)) (node (lf 1908967) (lf 1130517868430622782) (lf 1908967) (lf 1908967)) (node (lf 11543830552) (lf 1071978764487606342) (lf 11543830552) (lf 11543830552)))) (node (node (node (lf 1597587) (lf 100064618299446) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 15302230142) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082829) (lf 1103478674856214536) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105533) (lf 8559955859918876213260) (lf 2105533) (lf 2105533))) (node (node (lf 253969) (lf 1008923970718318603) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419007622332438) (lf 1103509462121775126) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211559) (lf 999887088273571862) (lf 3211559) (lf 3211559))) (node (node (lf 117110136283283) (lf 100064014286872) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614297269) (lf 1035947767908483130) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 3539287) (lf 855785095276511268) (lf 3539287) (lf 3539287))) (node (node (lf 8117414155484147122316) (lf 864776894657544220) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595480224) (lf 123159530176596) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 909361) (lf 138003608223814) (lf 909361) (lf 909361)) (lf 119852807421963))) (node (node (node (lf 11074084997) (lf 13690683403) (lf 11074084997) (lf 11074084997)) (node (lf 12416491657) (lf 12080070708) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 1044936278015803404) (lf 3219847) (lf 3219847))) (node (node (lf 927837190414745734) (lf 1867911) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953460881) (lf 8043744286519220420662) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 134701315784742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506485) (lf 8191210135125922136086) (lf 3506485) (lf 3506485))) (node (node (lf 84022336846697872777953286) (lf 136353133035544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559197) (lf 13691781184) (lf 12953559197) (lf 12953559197)) (node (lf 15369789635) (lf 1130507971886301232) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 8560289140584953397286) (lf 3457383) (lf 3457383))) (node (node (lf 123158188531856) (lf 116558702215196) (lf 123158188531856) (lf 123158188531856)) (node (lf 178126521409540) (lf 15302574166) (lf 178126521409540) (lf 178126521409540)) (node (lf 2007219) (lf 1130531064717836382) (lf 2007219) (lf 2007219)) (lf 85770967138332))) (node (node (node (lf 1368199) (lf 136348770959418) (lf 1368199) (lf 1368199)) (node (lf 1342104577880973322) (lf 8486457135990288580660) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 15101206673) (lf 1130525561656688652) (lf 15101206673) (lf 15101206673)) (node (lf 3195149) (lf 999887088139354132) (lf 3195149) (lf 3195149))) (node (node (lf 14027071633) (lf 136348502573176) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 1117018064128245814) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101305037) (lf 138004279853160) (lf 15101305037) (lf 15101305037)) (node (lf 3408193) (lf 8781505947684724785178) (lf 3408193) (lf 3408193))) (node (node (lf 50031738724379) (lf 119855223881752) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 125357211500608) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 108203214782563847118798918) (lf 134703329247300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3416479) (lf 1044939579503476798) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 136349911810076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 136354072559706) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023543) (lf 87970057601032) (lf 2023543) (lf 2023543)) (lf 100067101990966)))) (node (node (node (node (lf 1106053) (lf 954862086377865268) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 119860459044954) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486230763019452426) (lf 16644030584) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 206716307161192) (lf 720657313635139596) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887580933094851559428) (lf 13691314302) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228259887) (lf 125356406194228) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 1130494776001740822) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162395) (lf 999880487445512212) (lf 3162395) (lf 3162395))) (node (node (lf 15944596496403) (lf 981883680853491736) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015642841255) (lf 963886874261880890) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025162959) (lf 138001058676774) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178833) (lf 107764488863812) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 8043591149838238384156) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 15302492286) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 1103512763341062206) (lf 1957999) (lf 1957999)) (lf 100064618266648))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 136350985601144) (lf 12416508069) (lf 12416508069)) (node (lf 936861435992506508) (lf 1130507969201946632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058959936684220) (lf 8781343810401557757964) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 647199) (lf 117656804900950) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 864791192469504054) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1130496975293464602) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326247) (lf 828753600967917590) (lf 3326247) (lf 3326247))) (node (node (lf 117110136283269) (lf 15301296152) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 15033172026) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 1130507971483648042) (lf 15101305041) (lf 15101305041)) (node (lf 3539291) (lf 828759099599880230) (lf 3539291) (lf 3539291))) (node (node (lf 6375596059) (lf 125354795024412) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1117018066141511764) (lf 4765294659) (lf 4765294659)) (node (lf 860241) (lf 138004682096710) (lf 860241) (lf 860241)) (lf 126452897726488))) (node (node (node (lf 13221601413) (lf 117657073008698) (lf 13221601413) (lf 13221601413)) (node (lf 15637881009) (lf 7822284277342989189172) (lf 15637881009) (lf 15637881009)) (node (lf 14966989007) (lf 1130493675819008012) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 675621312663830548) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 15301927038) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 9150548930943806783542) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 138000521756720) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424567) (lf 8191291199919214952470) (lf 3424567) (lf 3424567))) (node (node (lf 100065692762246) (lf 14227767320) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 9150539929242110165056) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 138000521019440) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359091) (lf 1044936280029069354) (lf 3359091) (lf 3359091))) (node (node (lf 2886000675) (lf 9150548916650155622428) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 9150621006130030886998) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603)) (lf 954848891969896476))) (node (node (node (lf 1188959098322862084) (lf 963875882702389312) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 95669055742090) (lf 8043744285419708792884) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 137999447916564) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 85765799510040) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1035927978309894198) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832738461) (lf 1103478676735262756) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 747687708834709540) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 1867800) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 981901280690258004) (lf 105565935550638) (lf 105565935550638)) (node (lf 9076870068535266394278) (lf 138002266783818) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441023) (lf 114361557975110) (lf 3441023) (lf 3441023))) (node (node (lf 11611185315) (lf 981883686356729908) (lf 11611185315) (lf 11611185315)) (node (lf 12027736550504384708614) (lf 15302656096) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447)) (lf 13691617419))))) (node (node (node (node (node (lf 155653) (lf 15302230155) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 981884785868357686) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027366537) (lf 15033417824) (lf 14027366537) (lf 14027366537)) (node (lf 7986798647) (lf 855785093397463048) (lf 7986798647) (lf 7986798647))) (node (node (lf 1138699) (lf 12886007872) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8265123228703135580212) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698586323) (lf 1130507970007253012) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 828759098391920660) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 1116978477548142616) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 981890277923356730) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 1130514568150859812) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 1044925284241702948) (lf 3162439) (lf 3162439))) (node (node (lf 85772310036618) (lf 16643981336) (lf 85772310036618) (lf 85772310036618)) (node (lf 1581121) (lf 116561923784788) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 134705745166440) (lf 1908841) (lf 1908841)) (node (lf 98965106622475) (lf 999913478834339920) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 1138823) (lf 981883684142137396) (lf 1138823) (lf 1138823)) (node (lf 10847144907794593103878) (lf 1008926174841929818) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 1130488177992351752) (lf 120410416439491) (lf 120410416439491)) (node (lf 9445854497302812360888) (lf 828743704692031500) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 112710479093893) (lf 1035944471588290644) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 963870381587251254) (lf 4228243495) (lf 4228243495)) (node (lf 14295802005) (lf 138001058545686) (lf 14295802005) (lf 14295802005)) (node (lf 3375389) (lf 7674539171474529533974) (lf 3375389) (lf 3375389))) (node (node (lf 46730922074117) (lf 1116991671687872536) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 981902372551442490) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610177982670) (lf 1130514568285077542) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391829) (lf 130854233047150) (lf 3391829) (lf 3391829))) (node (node (lf 103914654638221) (lf 9150395794262824747036) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 8043744303011894837332) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040902830) (lf 1130525565414785092) (lf 16040902830) (lf 16040902830)) (lf 105562176487448))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (node (lf 15637815463) (lf 819754096684089396) (lf 15637815463) (lf 15637815463)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 17249018081) (lf 909815095054909452) (lf 17249018081) (lf 17249018081))) (node (node (lf 1433745) (lf 119855828156506) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 1035940076695896118) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16711950551) (lf 1130507970409906202) (lf 16711950551) (lf 16711950551)) (node (lf 3178801) (lf 7674638250666331865110) (lf 3178801) (lf 3178801))) (node (node (lf 954862087519248516) (lf 125357210992664) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34638576050203) (lf 15435874362) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248821409) (lf 1130525563669954602) (lf 17248821409) (lf 17248821409)) (node (lf 3318163) (lf 936849888703545382) (lf 3318163) (lf 3318163))) (node (node (lf 123705863938193) (lf 9150449837458353291292) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235326147) (lf 119861129461846) (lf 15235326147) (lf 15235326147)) (node (lf 974899) (lf 1130531063375659082) (lf 974899) (lf 974899)) (lf 94568470077468))) (node (node (node (lf 1105927) (lf 15301296139) (lf 1105927) (lf 1105927)) (node (lf 1044931881714614408) (lf 125358017249332) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1071978771065200842) (lf 134702523580428) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3178761) (lf 792721505279934484) (lf 3178761) (lf 3178761))) (node (node (lf 10805715085) (lf 126452897923174) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 119858981978166) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956933029609626) (lf 16442982470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522875) (lf 936836693758705690) (lf 3522875) (lf 3522875))) (node (node (lf 153933305790484) (lf 1035945568885194776) (lf 153933305790484) (lf 153933305790484)) (node (lf 69823350956087) (lf 1026940574693539904) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867796758692) (lf 1130525564072607792) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424633) (lf 999900284157935664) (lf 3424633) (lf 3424633))) (node (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 13758931077) (lf 123159932829786) (lf 13758931077) (lf 13758931077)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763)) (lf 1116978478555529244)))) (node (node (node (node (lf 155659) (lf 11543756811) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 13691617338) (lf 12148056197) (lf 12148056197)) (node (lf 1908945) (lf 126459139047526) (lf 1908945) (lf 1908945)) (node (lf 16712130743) (lf 999900281473581064) (lf 16712130743) (lf 16712130743))) (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 981883683269722164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1103509461987557396) (lf 14430134419) (lf 14430134419)) (node (lf 3277079) (lf 101165002440724) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 117659287601176) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1116998268757737530) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 1103509463061299236) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293511) (lf 91270203097126) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 954857689472204828) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 1008926176989413466) (lf 21475369008) (lf 21475369008)) (node (lf 15638257893) (lf 1130511271360757822) (lf 15638257893) (lf 15638257893)) (node (lf 136348502523915) (lf 1071978769453793374) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1204363) (lf 98965107228724) (lf 1204363) (lf 1204363)) (node (lf 11745419427) (lf 126459139424358) (lf 11745419427) (lf 11745419427)) (node (lf 981896882577490058) (lf 1103473177297993736) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056381) (lf 7453151215494289850380) (lf 2056381) (lf 2056381))) (node (node (lf 7526974222789667537028) (lf 981902375571374166) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1116992771199549494) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 1130514567211335702) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178789) (lf 101165808402454) (lf 3178789) (lf 3178789))) (node (node (lf 83418980732527781374738436) (lf 954863182198259736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 117656200593466) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556818512) (lf 1103509463195516966) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359063) (lf 936859783905542218) (lf 3359063) (lf 3359063))) (node (node (lf 8117288054694580748428) (lf 8264961085922410414108) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7121298999747529801888) (lf 119860995244116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131407076245678) (lf 138002265882694) (lf 131407076245678) (lf 131407076245678)) (lf 117656804573208))) (node (node (node (lf 4630814725) (lf 100064618856502) (lf 4630814725) (lf 4630814725)) (node (lf 12416589989) (lf 963869282075623476) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 1130531058946473992) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 8191102043237306908684) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 1117015860944044043) (lf 1433735) (lf 1433735)) (node (lf 12953460909) (lf 1026937275487518774) (lf 12953460909) (lf 12953460909)) (node (lf 2040033) (lf 1130525562596212762) (lf 2040033) (lf 2040033)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413))) (node (node (lf 30238650343447) (lf 15302492184) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414162721943142426) (lf 954875284074168384) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024067) (lf 134702523875376) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 936839987327451174) (lf 3490145) (lf 3490145))) (node (node (lf 123156108116112) (lf 8043735265026314502172) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 2056437) (lf 1130531063778312272) (lf 2056437) (lf 2056437)) (lf 810733698323546123))) (node (node (node (lf 581639) (lf 475147) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 8043735278220454035508) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 1130514566540247052) (lf 15101206735) (lf 15101206735)) (node (lf 3293449) (lf 87970862907412) (lf 3293449) (lf 3293449))) (node (node (lf 11879456905) (lf 1106046) (lf 11879456905) (lf 11879456905)) (node (lf 819754100241744018) (lf 1008906380545622070) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832853197) (lf 138002669240400) (lf 14832853197) (lf 14832853197)) (node (lf 3309887) (lf 8781415875692177211418) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 1035947767908483096) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 1035953271506518080) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 1130534360165761072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539321) (lf 104465953243198) (lf 3539321) (lf 3539321))) (node (node (lf 15235080355) (lf 1117018062383415324) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 125358956331098) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007269) (lf 101165808287752) (lf 2007269) (lf 2007269)) (lf 98967589650443)))) (node (node (node (node (lf 548883) (lf 864790093830291508) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 11543756858) (lf 125906229502117) (lf 125906229502117)) (node (lf 127557309071496) (lf 136354877866086) (lf 127557309071496) (lf 127557309071496)) (node (lf 1117028512710705334) (lf 1071931485487415304) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1663115) (lf 15302492295) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1035953270701211700) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 3408153) (lf 1071957876316946452) (lf 3408153) (lf 3408153))) (node (node (lf 14161240211) (lf 819754091852234776) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 123158993305658) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 1103478676869480486) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244363) (lf 855780696961564720) (lf 3244363) (lf 3244363))) (node (node (lf 1279038238836817932) (lf 810733698726395932) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 126459139686502) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 1130525565012131902) (lf 16712016101) (lf 16712016101)) (node (lf 11543863320) (lf 8781695136252470034526) (lf 11543863320) (lf 11543863320)))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 15503646887) (lf 15436447846) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 1130500272620437512) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007261) (lf 8781316788803793485836) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 1035945571099918422) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 1026926280371077174) (lf 12819226795) (lf 12819226795)) (node (lf 14430134423) (lf 1130534358420930582) (lf 14430134423) (lf 14430134423)) (node (lf 3227943) (lf 1044923084547358742) (lf 3227943) (lf 3227943))) (node (node (lf 99516339626117) (lf 105557411708952) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 14630469690) (lf 12953526455) (lf 12953526455)) (node (lf 17248821471) (lf 1103478677137915946) (lf 17248821471) (lf 17248821471)) (node (lf 3359067) (lf 999900283352629284) (lf 3359067) (lf 3359067))) (node (node (lf 8117414157133615890572) (lf 112160655491100) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933327044768) (lf 1008922873220038740) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449944145) (lf 134705744511046) (lf 7449944145) (lf 7449944145)) (lf 119856096296984))) (node (node (node (lf 13221568645) (lf 116557292929082) (lf 13221568645) (lf 13221568645)) (node (lf 15637880997) (lf 1116991671687921716) (lf 15637880997) (lf 15637880997)) (node (lf 7449731143) (lf 1130485979237498892) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 720658413683654676) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 1867787) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1026938374999162934) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558297154224275530) (lf 137999850668070) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522869) (lf 7674728322658879438870) (lf 3522869) (lf 3522869))) (node (node (lf 84023517438318590189256710) (lf 981901273039798296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 1117004870659801152) (lf 12685058221) (lf 12685058221)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603)) (node (lf 3285391) (lf 8781650069469870669862) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 9150539909450900865052) (lf 1335331) (lf 1335331)) (node (lf 13758931139) (lf 1117018066275729494) (lf 13758931139) (lf 13758931139)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439)) (lf 85771235573788))) (node (node (node (lf 1122313) (lf 9060728890) (lf 1122313) (lf 1122313)) (node (lf 10994520702000933650442) (lf 116560312827956) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1008921229322190992) (lf 1103509461450686476) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244301) (lf 1044923084413141012) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 94568469200920) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 125356540411958) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101304989) (lf 134706147623022) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 1071941381092065306) (lf 3440961) (lf 3440961))) (node (node (lf 50029859659795) (lf 125359358738456) (lf 50029859659795) (lf 50029859659795)) (node (lf 96114251527134608856825886) (lf 126456722931776) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526567) (lf 16443179078) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 1071961177267748926) (lf 3359103) (lf 3359103))) (node (node (lf 1351717) (lf 10470015004) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 14630764634) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523817079) (lf 936836692550746120) (lf 8523817079) (lf 8523817079)) (lf 11543199755)))) (node (node (node (node (lf 1138821) (lf 963869285364187188) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1671340) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1130480481410842632) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 25233924214) (lf 6051198665889813790732) (lf 25233924214) (lf 25233924214))) (node (node (lf 1206973497100812292) (lf 963886877550231636) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7449485359) (lf 12080627764) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 1130496975025029142) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195163) (lf 1044916484390305812) (lf 3195163) (lf 3195163))) (node (node (lf 46730922074131) (lf 1008905279020367896) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642742935) (lf 981901273039798330) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708973774) (lf 1130507971215212582) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211601) (lf 12349341766) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 8264952078723155656732) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 15436709990) (lf 141300197744801) (lf 141300197744801)) (node (lf 8523735143) (lf 1130534361105285182) (lf 8523735143) (lf 8523735143)) (lf 100064886702104))) (node (node (node (lf 1409359877) (lf 963870384875814966) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 819754092120686644) (lf 11208532105) (lf 11208532105)) (node (lf 990906280989769868) (lf 1103489669972656136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438225983) (lf 747685508469276684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647215) (lf 117657073336406) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 954875283403079734) (lf 16040583343) (lf 16040583343)) (node (lf 15101255893) (lf 1103478676064174106) (lf 15101255893) (lf 15101255893)) (node (lf 3162411) (lf 747680006213517334) (lf 3162411) (lf 3162411))) (node (node (lf 810733704834072708) (lf 475160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 126459138850874) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304993) (lf 1130511270018580522) (lf 15101304993) (lf 15101304993)) (node (lf 3211615) (lf 855785095410728998) (lf 3211615) (lf 3211615))) (node (node (lf 4228112407) (lf 10469457948) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 125358553677908) (lf 5033730115) (lf 5033730115)) (node (lf 860209) (lf 1103496271471706186) (lf 860209) (lf 860209)) (lf 1105944))) (node (node (node (lf 11074183301) (lf 119855827861562) (lf 11074183301) (lf 11074183301)) (node (lf 15637815433) (lf 1026926280236859444) (lf 15637815433) (lf 15637815433)) (node (lf 16040730831) (lf 1130494775330652172) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 720660612706942996) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 963870384271835190) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 16443179168) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359035) (lf 8560226081394077073430) (lf 3359035) (lf 3359035))) (node (node (lf 117657878806662) (lf 1117009263874179096) (lf 117657878806662) (lf 117657878806662)) (node (lf 35738356244535) (lf 954868682575216704) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099005867797004484) (lf 1130514568956166192) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391859) (lf 1071957877793341482) (lf 3391859) (lf 3391859))) (node (node (lf 3422871587) (lf 1026940572277620764) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 1035945570495938646) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056419) (lf 720657313366704136) (lf 2056419) (lf 2056419)) (lf 954848892238331932))) (node (node (node (lf 1188963496369373188) (lf 981890281211904064) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 94569476931722) (lf 8265105214304626065460) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933443) (lf 1103473178103300116) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 7010510426915794632724) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 981870486713761816) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 12214845494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826911) (lf 1130500274499485732) (lf 1826911) (lf 1826911)) (node (lf 3178821) (lf 101166076919844) (lf 3178821) (lf 3178821))) (node (node (lf 85232590831888008332066826) (lf 136354743648280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466742) (lf 125358554316884) (lf 12886466742) (lf 12886466742)) (node (lf 1071984270166999206) (lf 134704134553680) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3506559) (lf 122058139484230) (lf 3506559) (lf 3506559))) (node (node (lf 12148056227) (lf 125356406571060) (lf 12148056227) (lf 12148056227)) (node (lf 12027736550504854511622) (lf 1117018066946818144) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8523800679) (lf 747672309632122888) (lf 8523800679) (lf 8523800679)) (lf 116559776374868))))) (node (node (node (node (node (lf 286725) (lf 1409163) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 125356540788790) (lf 12148121765) (lf 12148121765)) (node (lf 1908933) (lf 1117015861346893920) (lf 1908933) (lf 1908933)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575))) (node (node (lf 106507) (lf 12885426187) (lf 106507) (lf 106507)) (node (lf 103915460059277) (lf 1026940573888233524) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 1103489670777962516) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 8191147083631627206676) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 85770362912792) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 125357210992698) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825364451415) (lf 1103496268921569316) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211591) (lf 792724804620124198) (lf 3211591) (lf 3211591))) (node (node (lf 981870491076804746) (lf 1032216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926223028272) (lf 981902380201885782) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032807) (lf 138004280049768) (lf 8121032807) (lf 8121032807)) (node (lf 100064618266635) (lf 1044949475108126800) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1204359) (lf 125356406267956) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 125358956707930) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8043708269824413548682) (lf 137999447818248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056411) (lf 7010429357724455305228) (lf 2056411) (lf 2056411))) (node (node (lf 112711552835717) (lf 14227767307) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 981884780365168694) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 1130507970141470742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3391773) (lf 738678309885607958) (lf 3391773) (lf 3391773))) (node (node (lf 46732801155093) (lf 98964502642712) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 1008923970718318650) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 936856485370658884) (lf 3424597) (lf 3424597))) (node (node (lf 121506840682637) (lf 810733703289798684) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197695665) (lf 1026938377012428884) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407076245678) (lf 1103509465208782916) (lf 131407076245678) (lf 131407076245678)) (lf 105562444922904))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 12416508041) (lf 864790088797077556) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 1130517864806744072) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 936836692819181580) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695889) (lf 119856096591962) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 13691699254) (lf 11879702701) (lf 11879702701)) (node (lf 2040023) (lf 137999044624410) (lf 2040023) (lf 2040023)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 12885426200) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 126452293746746) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 141302345375905) (lf 1103509463463952426) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375457) (lf 999900283486847014) (lf 3375457) (lf 3375457))) (node (node (lf 123708011454621) (lf 864776898818342940) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161633475) (lf 9150566962934502342742) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987)) (lf 94568469200907))) (node (node (node (lf 73735) (lf 15301959738) (lf 73735) (lf 73735)) (node (lf 1044936279761125512) (lf 13691682868) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1712209) (lf 138001058463756) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 101165808386068) (lf 3211529) (lf 3211529))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 981884782781349942) (lf 12148170899) (lf 12148170899)) (node (lf 9224362949183415074970) (lf 16845635654) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211583) (lf 828752501724708890) (lf 3211583) (lf 3211583))) (node (node (lf 1261021641035644936) (lf 117656200593432) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823350956079) (lf 119859653066816) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 1103509463866605616) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 15235063971) (lf 1008892086894460956) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 9150593986731289870426) (lf 15369674949) (lf 15369674949)) (node (lf 1728691) (lf 828744803935240200) (lf 1728691) (lf 1728691)) (lf 85770967695388)))) (node (node (node (node (lf 286731) (lf 819754097288069172) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 119858310889530) (lf 15369412773) (lf 15369412773)) (node (lf 1712265) (lf 16644866168) (lf 1712265) (lf 1712265)) (node (lf 16577781975) (lf 1044936277747367944) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155211) (lf 105562176995392) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 1026943872423166004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 1130531059751780372) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 936849887495585812) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 123156845821976) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 105561572507706) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364418591) (lf 1130531060825522212) (lf 69825364418591) (lf 69825364418591)) (node (lf 3342663) (lf 936839992696242214) (lf 3342663) (lf 3342663))) (node (node (lf 15944730714125) (lf 981879287236476956) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 14631403610) (lf 106115691421873) (lf 106115691421873)) (node (lf 16712016103) (lf 138001460543550) (lf 16712016103) (lf 16712016103)) (node (lf 85770966892568) (lf 1071984267011932264) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1335435) (lf 98964502642699) (lf 1335435) (lf 1335435)) (node (lf 12282290339) (lf 1867948) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 1130494775062216712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105589) (lf 7674512144379207122956) (lf 2105589) (lf 2105589))) (node (node (lf 7527046280383705464964) (lf 981902372551442443) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 100064014319670) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1130517865746268182) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 855771900197453846) (lf 3195173) (lf 3195173))) (node (node (lf 99516339626131) (lf 125356539822104) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 1008926169741606970) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556818512) (lf 1130531060959739942) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424599) (lf 828753601907441700) (lf 3424599) (lf 3424599))) (node (node (lf 8117414157133615939732) (lf 100066027552796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545776) (lf 9150566961834990714964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909417) (lf 134704133701702) (lf 909417) (lf 909417)) (lf 117657073008664))) (node (node (node (lf 9463472261) (lf 100064887291958) (lf 9463472261) (lf 9463472261)) (node (lf 11879620745) (lf 981883680853540916) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 1130534357481406472) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 936849886958714892) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 123154363039840) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 136354475983060) (lf 1130531060154433562) (lf 136354475983060) (lf 136354475983060)) (node (lf 3391797) (lf 999900282413105174) (lf 3391797) (lf 3391797))) (node (node (lf 47830836387863) (lf 126457528238104) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559221) (lf 125358017347648) (lf 12953559221) (lf 12953559221)) (node (lf 6913024035) (lf 138001058758704) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 999890383050162214) (lf 3514795) (lf 3514795))) (node (node (lf 123158188531868) (lf 1026937273742688284) (lf 123158188531868) (lf 123158188531868)) (node (lf 1459212463387459588) (lf 1008923972731666518) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2007267) (lf 1130534362313244752) (lf 2007267) (lf 2007267)) (lf 810733704162213916))) (node (node (node (lf 1122439) (lf 1138746) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 8265096207105371308084) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101206733) (lf 1103496267310956556) (lf 15101206733) (lf 15101206733)) (node (lf 3326217) (lf 909815095591780372) (lf 3326217) (lf 3326217))) (node (node (lf 14026940553) (lf 1032203) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 1035953270835429430) (lf 1482805) (lf 1482805)) (node (lf 14832853149) (lf 138003608764510) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 999900282681540634) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 14630469656) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705591) (lf 15302393920) (lf 69823216705591) (lf 69823216705591)) (node (lf 56631493189671) (lf 134702926594110) (lf 56631493189671) (lf 56631493189671)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 125354795581468) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 126458467762266) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007253) (lf 855771899257929736) (lf 2007253) (lf 2007253)) (lf 98967590363188)))) (node (node (node (node (lf 548899) (lf 954862086109429812) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 12886310976) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 15436071014) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 5534689831825006821388) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1671179) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 15302295604) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 134700913049622) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490073) (lf 855765297758978068) (lf 3490073) (lf 3490073))) (node (node (lf 7748434236364146507923) (lf 98959939239960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 1671226) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195735) (lf 1130500274633703462) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260747) (lf 936845490254381104) (lf 3260747) (lf 3260747))) (node (node (lf 156132597465100) (lf 7084360458003596869660) (lf 156132597465100) (lf 156132597465100)) (node (lf 141300197744825) (lf 1867980) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908965) (lf 1103509464806129726) (lf 1908965) (lf 1908965)) (lf 98965106622488))) (node (node (node (lf 7158066364012550996100) (lf 864791193341919286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 16644407416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 134702523547656) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007229) (lf 7674521151578461880332) (lf 2007229) (lf 2007229))) (node (node (lf 647185) (lf 14362001419) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (node (lf 14967038103) (lf 137999447965722) (lf 14967038103) (lf 14967038103)) (node (lf 3260711) (lf 1071944682311630870) (lf 3260711) (lf 3260711))) (node (node (lf 117108525670533) (lf 116553870163992) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 1117012562409111610) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321377) (lf 1130500274902138922) (lf 15101321377) (lf 15101321377)) (node (lf 3391835) (lf 1071957877390688292) (lf 3391835) (lf 3391835))) (node (node (lf 2080595991) (lf 954848888547131420) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 1035953272848695380) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449944113) (lf 138004279394374) (lf 7449944113) (lf 7449944113)) (lf 123154362794008))) (node (node (node (lf 10000375941) (lf 116553870163979) (lf 10000375941) (lf 10000375941)) (node (lf 15637717129) (lf 98964502691892) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 1130488178260787212) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 6124994653782087483412) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 1867915) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8486466144289054965814) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275482) (lf 138000119103530) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3359031) (lf 936831191234428950) (lf 3359031) (lf 3359031))) (node (node (lf 84023517546408279781031942) (lf 125358553333784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058205) (lf 1026937276158607424) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 1130511270421233712) (lf 15504007363) (lf 15504007363)) (node (lf 3309935) (lf 855785095679164458) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 8043744272225569259548) (lf 2617548835) (lf 2617548835)) (node (lf 14295802051) (lf 125358687895638) (lf 14295802051) (lf 14295802051)) (node (lf 2023651) (lf 1103512766159634536) (lf 2023651) (lf 2023651)) (lf 864776899690758172))) (node (node (node (lf 9739988966106397196292) (lf 9329164346) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218878664867) (lf 9150539922645040398388) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221))) (node (node (lf 7674638256168252833928) (lf 810733698323546136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347742228) (lf 126456051843126) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832804045) (lf 138004682506350) (lf 14832804045) (lf 14832804045)) (node (lf 3506497) (lf 8781559990880253329434) (lf 3506497) (lf 3506497))) (node (node (lf 50031738740763) (lf 123153758814232) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251522628260181950494) (lf 12885934144) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805726941351) (lf 16845832262) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 1044942878038360132) (lf 3383707) (lf 3383707))) (node (node (lf 1315079680977813508) (lf 112162267037748) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12027664488512300269574) (lf 1117012562812010586) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121147495) (lf 999887087334047752) (lf 8121147495) (lf 8121147495)) (lf 11543863354)))) (node (node (node (node (lf 1204357) (lf 963869282075574283) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 963886880033259604) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 1103463281693196296) (lf 113813212455107) (lf 113813212455107)) (node (lf 25233924200) (lf 6124985642184786214924) (lf 25233924200) (lf 25233924200))) (node (node (lf 1206980094371930122) (lf 963886874261880843) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 3154468903) (lf 1116991672091082804) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 1103478675795738646) (lf 14295916741) (lf 14295916741)) (node (lf 3244315) (lf 1071938082557181972) (lf 3244315) (lf 3244315))) (node (node (lf 29139004497941) (lf 125356405587992) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 125358553333818) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373654) (lf 1103489671985922086) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244369) (lf 114361558630480) (lf 3244369) (lf 3244369))) (node (node (lf 88521223348365) (lf 1026919681556381724) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557171377) (lf 126457528434790) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927727) (lf 134703328313412) (lf 7449927727) (lf 7449927727)) (lf 9060171800))) (node (node (node (lf 2483101701) (lf 1008906381149601846) (lf 2483101701) (lf 2483101701)) (node (lf 15637733541) (lf 7084369478396991160372) (lf 15637733541) (lf 15637733541)) (node (lf 990904631520952460) (lf 134699301781512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1720444884563640414) (lf 101165808320524) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 81605370723245044590002182) (lf 1008926169741606923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 963882482657837110) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761493) (lf 1130500273828397082) (lf 1761493) (lf 1761493)) (node (lf 3195179) (lf 7674593214670058078230) (lf 3195179) (lf 3195179))) (node (node (lf 954848892909928580) (lf 8456192024) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622837) (lf 1867834) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 138000118366250) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244383) (lf 882806693175001126) (lf 3244383) (lf 3244383))) (node (node (lf 6375596055) (lf 918839887569354780) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 126458065109076) (lf 5033746499) (lf 5033746499)) (node (lf 663601) (lf 1130517869235929162) (lf 663601) (lf 663601)) (lf 136348502523928))) (node (node (node (lf 13221666949) (lf 119852807700491) (lf 13221666949) (lf 13221666949)) (node (lf 15637880969) (lf 9150449850652492824628) (lf 15637880969) (lf 15637880969)) (node (lf 14966972619) (lf 1130496974353940492) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 828747003763834900) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 15436177510) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 8265123229802647207990) (lf 3691405347) (lf 3691405347)) (node (lf 122610245001371) (lf 16845832352) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391803) (lf 8560289131788860375062) (lf 3391803) (lf 3391803))) (node (node (lf 963870385950048390) (lf 981902372551442456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244511) (lf 1026938375670251584) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099005867797004452) (lf 1103496269726875696) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3252619) (lf 8781695107665167712298) (lf 3252619) (lf 3252619))) (node (node (lf 6644097059) (lf 119857237147676) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 14362329174) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056403) (lf 828743704423596040) (lf 2056403) (lf 2056403)) (lf 963856091224653852))) (node (node (node (lf 1188963496839159814) (lf 1008911878976176192) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 95668988559498) (lf 1026938374864945204) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 1103478675661520916) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 747678906701889556) (lf 3260687) (lf 3260687))) (node (node (lf 3422724115) (lf 125354794778648) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 1116992771602710582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690034775) (lf 134702523777060) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195205) (lf 882795697656070180) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897477251082) (lf 15301853208) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12886466734) (lf 1035944476218802260) (lf 12886466734) (lf 12886466734)) (node (lf 1108013067185963174) (lf 138002669437008) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3539327) (lf 127555697705030) (lf 3539327) (lf 3539327))) (node (node (lf 15369281699) (lf 12081004596) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 125359358984288) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800663) (lf 8191102041038283653128) (lf 8523800663) (lf 8523800663)) (lf 116559776407636))))) (node (node (node (node (node (lf 548869) (lf 136350985674872) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 12215222326) (lf 11611185285) (lf 11611185285)) (node (lf 1613961) (lf 15436906598) (lf 1613961) (lf 1613961)) (node (lf 16712130791) (lf 101164197134344) (lf 16712130791) (lf 16712130791))) (node (node (lf 221195) (lf 12886040640) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 134700107087892) (lf 14295916691) (lf 14295916691)) (node (lf 3211543) (lf 855785094202769428) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 98967589650456) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1035933474257109050) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 1130517866685792292) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227975) (lf 101166211137574) (lf 3227975) (lf 3227975))) (node (node (lf 119857237680266) (lf 810742501396086812) (lf 119857237680266) (lf 119857237680266)) (node (lf 21475369022) (lf 125358688534614) (lf 21475369022) (lf 21475369022)) (node (lf 136904835916005) (lf 134706147819630) (lf 136904835916005) (lf 136904835916005)) (node (lf 116557292929035) (lf 1071971072872398928) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1335431) (lf 1035926879402246196) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 14631141466) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 927853687049044106) (lf 1103472077786349576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 112711552966797) (lf 1117009264881107028) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 125356539854902) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1103489670912180246) (lf 1761367) (lf 1761367)) (node (lf 3440925) (lf 747685509140365334) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 100059450884120) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 125358687567930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818512) (lf 1130517866820010022) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490133) (lf 114359947362374) (lf 3490133) (lf 3490133))) (node (node (lf 103914386137229) (lf 7084369465202851627036) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695649) (lf 963886876946251860) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040706222) (lf 1130531062973005892) (lf 16040706222) (lf 16040706222)) (lf 116557292929048))) (node (node (node (lf 2483200005) (lf 1116992772206690358) (lf 2483200005) (lf 2483200005)) (node (lf 15637880999) (lf 112162266103860) (lf 15637880999) (lf 15637880999)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 17248821441) (lf 828753600296828940) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 15033491552) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 8043735279319965663286) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843413) (lf 1130514567479771162) (lf 1843413) (lf 1843413)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337))) (node (node (lf 30238247673875) (lf 105561572507672) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814629402) (lf 1032250) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9445746397716005126304) (lf 1130531061228175402) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408225) (lf 1044936279760633894) (lf 3408225) (lf 3408225))) (node (node (lf 123708011454609) (lf 1117004868243882012) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 981902374967394390) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 1130525566220091472) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94568470110236))) (node (node (node (lf 188423) (lf 126452897726522) (lf 188423) (lf 188423)) (node (lf 1044936280432230536) (lf 1117004869854494772) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1513262256791076880) (lf 1130507969470382092) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 3227913) (lf 855771900063236116) (lf 3227913) (lf 3227913))) (node (node (lf 14026940557) (lf 16643981323) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 1026943872557383734) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 138002266587210) (lf 15101305051) (lf 15101305051)) (node (lf 3244351) (lf 828753601236353050) (lf 3244351) (lf 3244351))) (node (node (lf 153933305790472) (lf 1008926169741606936) (lf 153933305790472) (lf 153933305790472)) (node (lf 69823350956063) (lf 981890280339488832) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616135) (lf 1130531061630828592) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473785) (lf 1071957878195994672) (lf 3473785) (lf 3473785))) (node (node (lf 11476983971) (lf 1035953269090598940) (lf 11476983971) (lf 11476983971)) (node (lf 14295801989) (lf 15302606938) (lf 14295801989) (lf 14295801989)) (node (lf 9224480056518695862450) (lf 8191029983444245594120) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 85771236130844)))) (node (node (node (node (lf 548875) (lf 819754097556504628) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1409082) (lf 15369281669) (lf 15369281669)) (node (lf 15638077577) (lf 1867902) (lf 15638077577) (lf 15638077577)) (node (lf 16577781943) (lf 1071957875511640072) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 105562445430848) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 9150593965840568942644) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 999900282278887444) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 15302230040) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 116561923440698) (lf 101717107957911) (lf 101717107957911)) (node (lf 105784551419033653416149022) (lf 1130534359360454692) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162443) (lf 999890387479543846) (lf 3162443) (lf 3162443))) (node (node (lf 156132597514260) (lf 125355869569052) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691421857) (lf 1117012568046501978) (lf 106115691421857) (lf 106115691421857)) (node (lf 16712016103) (lf 1130514569895690302) (lf 16712016103) (lf 16712016103)) (node (lf 85771235328024) (lf 1044957166320730182) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1335443) (lf 98965375664180) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 136354744074360) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 1130496974085505032) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105565) (lf 8191020978444014092300) (lf 2105565) (lf 2105565))) (node (node (lf 139275) (lf 1008923973335646294) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 7822284278442500816950) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672278) (lf 1130525562327777302) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162407) (lf 87970997125142) (lf 3162407) (lf 3162407))) (node (node (lf 117108525670547) (lf 12214255640) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 125358956036154) (lf 12416639157) (lf 12416639157)) (node (lf 23623114832) (lf 1103512761730449446) (lf 23623114832) (lf 23623114832)) (node (lf 3490135) (lf 828755800930730020) (lf 3490135) (lf 3490135))) (node (node (lf 8117414157133615939724) (lf 819740902544556060) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 981901275455766612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 909393) (lf 138002668585030) (lf 909393) (lf 909393)) (lf 119855827861528))) (node (node (node (lf 10000343173) (lf 105562444922938) (lf 10000343173) (lf 10000343173)) (node (lf 15637815461) (lf 125356405637172) (lf 15637815461) (lf 15637815461)) (node (lf 7449731147) (lf 1103463281961631756) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 999900281742016524) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 126459139121254) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 954863185017077814) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 1130534358689366042) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 1044936278686892054) (lf 3424565) (lf 3424565))) (node (node (lf 47832447000599) (lf 1671192) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559213) (lf 1035940077366984768) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 1103486374122078256) (lf 15504023779) (lf 15504023779)) (node (lf 3539297) (lf 8191291208715307974694) (lf 3539297) (lf 3539297))) (node (node (lf 1008911880453062800) (lf 8486457122796149047324) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 178125514752004) (lf 1035953272982913110) (lf 178125514752004) (lf 178125514752004)) (node (lf 2007251) (lf 1103509466953613406) (lf 2007251) (lf 2007251)) (lf 819740903148535836))) (node (node (node (lf 1237127) (lf 136348502523962) (lf 1237127) (lf 1237127)) (node (lf 1342097980609806346) (lf 1026937275353301044) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14027432081) (lf 1130517865075179532) (lf 14027432081) (lf 14027432081)) (node (lf 3178765) (lf 936836693356052500) (lf 3178765) (lf 3178765))) (node (node (lf 11879587985) (lf 1138814) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 15302311990) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305045) (lf 134705744969832) (lf 15101305045) (lf 15101305045)) (node (lf 3375425) (lf 1044936278955327514) (lf 3375425) (lf 3375425))) (node (node (lf 50029725442067) (lf 1117012562409111576) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823216672815) (lf 1117018064799334464) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 138001461477438) (lf 61029808136231) (lf 61029808136231)) (node (lf 3219847) (lf 999903583229689918) (lf 3219847) (lf 3219847))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 1035947769519194202) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007221) (lf 882793497022201864) (lf 2007221) (lf 2007221)) (lf 100067101958198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954862082686615563) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 117661435789398) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175256455500754599946) (lf 1117019159881777254) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 206716307161192) (lf 5682263784414951669772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 9887580933094851559428) (lf 136353133158520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 1117018063994028084) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 137999447932950) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522841) (lf 936830091722801172) (lf 3522841) (lf 3522841))) (node (node (lf 1220629) (lf 864790088797028376) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 136353133035578) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195727) (lf 134702523793446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293515) (lf 104465953980478) (lf 3293515) (lf 3293515))) (node (node (lf 88521223397525) (lf 918833290499489820) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 136354744336504) (lf 106115691323553) (lf 106115691323553)) (node (lf 2040041) (lf 1130531062570352702) (lf 2040041) (lf 2040041)) (lf 98965375057944))) (node (node (node (lf 1089541) (lf 112162400952374) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 1409150) (lf 11879637157) (lf 11879637157)) (node (lf 990906280989769924) (lf 138001058430984) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1810621) (lf 7453178237092054122508) (lf 1810621) (lf 1810621))) (node (node (lf 385055) (lf 1117010364392734806) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 9150449851752004452406) (lf 12819226791) (lf 12819226791)) (node (lf 16577650839) (lf 1130494776270176282) (lf 16577650839) (lf 16577650839)) (node (lf 3309863) (lf 828752501456273430) (lf 3309863) (lf 3309863))) (node (node (lf 117110136348821) (lf 119852807700504) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 119855223881786) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 138001058709546) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440987) (lf 828755801064947750) (lf 3440987) (lf 3440987))) (node (node (lf 4228112411) (lf 963856087936090140) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 15302557780) (lf 1597507) (lf 1597507)) (node (lf 7449747505) (lf 134706147213382) (lf 7449747505) (lf 7449747505)) (lf 15301926936))) (node (node (node (lf 11074117765) (lf 117656804573242) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 918839889179967540) (lf 12416589961) (lf 12416589961)) (node (lf 14027448523) (lf 137999447851020) (lf 14027448523) (lf 14027448523)) (node (lf 3285391) (lf 828744804740546580) (lf 3285391) (lf 3285391))) (node (node (lf 3288473613) (lf 136354743771256) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 134701986873392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 999881586957139990) (lf 3408183) (lf 3408183))) (node (node (lf 118209782145171) (lf 1035944469373550616) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 116561118134336) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 134701986136112) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 999900283755282474) (lf 3482023) (lf 3482023))) (node (node (lf 2885984291) (lf 1026938373254332444) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 126458199326806) (lf 15369543875) (lf 15369543875)) (node (lf 2023635) (lf 1130534363923857512) (lf 2023635) (lf 2023635)) (lf 112160655245323))) (node (node (node (lf 9739988966106397196292) (lf 963875882433953856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 954862085505450036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 134700913033236) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 8191093040436098662420) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 819740897712504856) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 9150620988537844842550) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832803997) (lf 1130494776941264932) (lf 14832803997) (lf 14832803997)) (node (lf 3522881) (lf 8781650062872800903194) (lf 3522881) (lf 3522881))) (node (node (lf 50031738707987) (lf 126459138850840) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372719) (lf 1116998269160849472) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365787996386) (lf 134703731900490) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408255) (lf 1071964475802632260) (lf 3408255) (lf 3408255))) (node (node (lf 160531180961796) (lf 954862088592457780) (lf 160531180961796) (lf 160531180961796)) (node (lf 12027736546106338197510) (lf 1035953273654001760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121147479) (lf 1044923083607834632) (lf 8121147479) (lf 8121147479)) (lf 105564659515403)))) (node (node (node (node (lf 1335429) (lf 963869285632622644) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 14228488276) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 1103464381204840456) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130745) (lf 6272559594774731063308) (lf 16712130745) (lf 16712130745))) (node (node (lf 95118293082253) (lf 981901273039798283) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 864791188308705334) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 1130500273559961622) (lf 14295916693) (lf 14295916693)) (node (lf 3277083) (lf 8560289130689348747284) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 1035926877187244056) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 1117009263874179130) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373646) (lf 134701315047462) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342673) (lf 122058140024926) (lf 3342673) (lf 3342673))) (node (node (lf 103914654638229) (lf 8486313007608072929308) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 16644669560) (lf 106115557171361) (lf 106115557171361)) (node (lf 13503584176538181550126) (lf 138001863196740) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3892510731))) (node (node (node (lf 4630585349) (lf 125356540485686) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 7822239241346715402292) (lf 12416589991) (lf 12416589991)) (node (lf 990906280989720716) (lf 137997836664840) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1720444884563640382) (lf 855771899526365196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 981896881167351862) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 134702523695130) (lf 16711868629) (lf 16711868629)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331))) (node (node (lf 954862087519248530) (lf 112163071459352) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16711688377) (lf 136354743648314) (lf 16711688377) (lf 16711688377)) (node (lf 17248821457) (lf 1130514568553513002) (lf 17248821457) (lf 17248821457)) (node (lf 3277151) (lf 101166210400294) (lf 3277151) (lf 3277151))) (node (node (lf 6375858207) (lf 7822284264148849655836) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 14228111444) (lf 13624713411) (lf 13624713411)) (node (lf 7047094321) (lf 1130525565817438282) (lf 7047094321) (lf 7047094321)) (lf 9060728856))) (node (node (node (lf 13221798021) (lf 119856096297018) (lf 13221798021) (lf 13221798021)) (node (lf 828759099600830600) (lf 864790092957876276) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 1103478675124649996) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 747685509006147604) (lf 3514795) (lf 3514795))) (node (node (lf 5436219409) (lf 1117019160485757030) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 1026940574022451254) (lf 3691405331) (lf 3691405331)) (node (lf 9224371956933029675210) (lf 134702926397502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440955) (lf 855771900465889306) (lf 3440955) (lf 3440955))) (node (node (lf 117659959222406) (lf 1008923970718318616) (lf 117659959222406) (lf 117659959222406)) (node (lf 69823350956091) (lf 117660629778496) (lf 69823350956091) (lf 69823350956091)) (node (lf 9003056068993060733092) (lf 1130517867491098672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375481) (lf 855785096081817648) (lf 3375481) (lf 3375481))) (node (node (lf 11208532131) (lf 1026943870812553244) (lf 11208532131) (lf 11208532131)) (node (lf 14295867589) (lf 1117010363788755030) (lf 14295867589) (lf 14295867589)) (node (lf 2056371) (lf 8191020976244990836744) (lf 2056371) (lf 2056371)) (lf 1035913685262712860))) (node (node (node (lf 1122437) (lf 1035933476472012864) (lf 1122437) (lf 1122437)) (node (lf 97318390292645) (lf 9150548929844295155764) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 134702523645972) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 8191102047635353419796) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1035913683047514136) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 112163071459386) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825498701915) (lf 1130507971080994852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 90170691469348) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550638) (lf 14228750420) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365787996326) (lf 134705074077790) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 9059893259) (lf 130854232637510) (lf 9059893259) (lf 9059893259))) (node (node (lf 99517413499043) (lf 100067101327414) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712325) (lf 126458870415456) (lf 1712325) (lf 1712325)) (node (lf 8523800631) (lf 8781397851398063046664) (lf 8523800631) (lf 8523800631)) (lf 117659288002646))))))
set_option maxRecDepth 524288 in
private def p32753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xadc84090ad206e0df41c0833306363534313862b076a0e0c05882a10112189463282c30d861b1432686510d7619c46838fb1212a41840c58097000a09ba683c5b70b6a32b46e581b5047a332468390610316429a81bc051215a420483882b700e240dc82e837d07020c6c6a68c650706189484684410892115440280d101e2071c28f8dc6a06f0adc3158627206e0adc855508d8112035c84650ada10241c482382b71a6e42ae1888380a15303dc07f902f197101d603a800302a1429e06b8043214b025c161867121471dbc362508f8126115c0685081a10208e48475099a13202f2850c75d0d11427e2568ca2a13b1a2484dc75d0cf5426633e8fc302a1423e15b907f2102023483e807100a218ac313837d070203441c183b5063641e484746c98cb21b22847c625211e421c84a8fb1212e06d42db8caca12f16dc6645095a126332c0de8c92a12706d40dc8caea11f423c6a65091800e0fda847d08b0882423406d823b047a16d4625508d85364114033806b1951422e04380891971422606f80db1889420615b808d20fa01c4028862b0c4e177c2ee828921020df41c0838306220c6c83f83b501a241e481e81151a6e328c6a68cc1054206d40438441011a17742ed8067208a037c06d8d7d186e013422b80ad03ca10d41e45087997a06d464f503d811a067481e46858eda1a12821c075017a410c3315085895a0552841c7530d3d420615b822d070141fe315862701c640da83ec1e704f9413e1c8831106f50146028904f1ad641ee156907785960df2827d04f00a218ac15f8289056633d482e8d88a0d70a5c03480bd208a19ec1c1865506f61acc1808220a0ab40cc1c1830106f5414e82a86aea0a306d40a8504fa0a20c048278051050e35ac83b8c4d01b6019467a82831a920a54835905306fa072415b819d1a623244819803b0d5e193433180751b1205841898cb2a0f30664830505199ea41441bd507784a236227e6c2c31f9a088283ac76d0d5d41ce3b7869aa09f014483882ad06fa014482790718c5641be146829101220acc836506b80a218ac05f80c306fa0b3c835828d052241b60f0827ca0d7038c67a4fb58c4a10cc2188db91b52373403584450772419c6e9845d0a3e148c29284a71f6941a63b68702a0cf111403581b9017a19dc33d864d0caa1c64383846709fa0fd232bc69b0ede19e2004c17b0d361a7c32886570cf21c5405e8009082d41961569063872e0df2830c62520bf023c0c350398bbe174c0378071064e40e282ec39306f9416e08181588d171a2c3a986b4a0b3054403a90578d0a41563b686628d071dbc341505399ea41461c98d88a08f0244823504f872e33d2826c4310851412e32c86b680a3014451650498d6e02f432c867e8ab718942ad5047856609e281fc31307260dea81ac08f0ab540ce0ec822080a31894819837b070640d481f80c7019e0a4c15b82ad056634c46b58d4900d20764044805101620b0c361864d0d7609b48238dd30a3e4124667817502da33d40e2898ca09318940c381c519e9411e31281bd037232cc667855b82160622028c3830c4a176c2e58cf5208237347d88dd32076411406b80db18ea313402880ad086a16542ad5045858602f436190438eda19da820c0df05861b0c3268677017a11146dc503fa0660e0281ec055015140ee2288db8a073032c1c0503581860e02819d0330c4e174c2e58593066e188a819d033206a28d281bc3b506f901462ed85cb00a2014c2b050358b060d647d48a369f4b3e9430b5033946a375c2ed85d30b0a15dc5195031841a3f42817c625205b023c0c44fa98be63ea2815c3471fef0bc40f5cff70db507a60f481eb0bcd40a624b90278e4e186c32fc65f0ed140962f9901d0cc319843b95023868e171426a502182e2063a80fc72705b2197c36882f0a03b17cc320501b8ec21b363b886cca0331d8430d50138bde404a330c6610ebe186a80bc477092d40561aa8638a0270b8417d5011819e1482807c7730cc21b2c178500d8d9e14a2805c5c505e140262f9861aa00f078c01a50058cc21bba801c52908ee1d243928496a0031bd41c34fff88f213527fec5ff0c813fee1c383090dde1b563ba86d48d9f1c8c3b887468cbb1b3c1c3865d0de53fe63b98ff78eea1b2a7fac2d705e13fce0a783089fe31a9c392c7650e491cce39987750d451a5632f86949fdf197436c83089fdb1c84395c7750e553fae3538fe98eca1b3a7f3c02f006215627f2c6051fc7053c2574fe18bb617347d542c185820e2a7efc2b104ed3f7627a83eb086d3f6e30b8fd98a4e3f5e3b187650e913f562f5855a9fa711dc24a44ef89de072a7e8c5ef06720d3417c4fcf972e16145c94fcd8d5e3f2e3b686c29f930d3c31c4fc7818a072a7e2c7091f871d4c34541e58192033401a41e383c607942f34fc181d207227dfc46101a1124608484909f7b116428d4fbb81d2072a7dcc10302793ede278843e839f03040e74fb587ea119c381876d0e31151615785a88a7b151429e86389f6731042688c469f5f024c1df8fae9f6314dc22c851e9f5f10bc22b84249f5b13e41ab86389f570d44238c4f90c7111ae235847101a13ea630c8fa78c7e3e963af8fa38eea1dca7d0c5f70c353e7e2fc861a9f3b121424380349f370b6c1ad83449f33079c15882349f2f13f47cac47d09a5) (ReplayFast.packedGroup 6 0xc0c8988aa88c9b44241be8651215232f487d8cb7052e01a438b9071011a02bc884838321ea40e483f838101a20c0422f845b198e332404580df0c9a0b0c65c86c704fa1d740e986b30441401611c82888ca3177c2e9865122124014666855b222a43841be8327059608cc2d19105146533363288ccd06f60e446604ccda00a194488485cb0ba6189c89182cb0722411c65c9129048608cc3118ccd1466161451a5129996e0a7486585652251448e3289077a2120df2802c651221241dc51b4651a246172c2ef85db0ba64014661912b059644c4328835f226a0c8c11b8243225d44d62e585db04960964897c55d181d19468919005198644ac1659131058a177c2e98651046644bc19146518b461944667512ba00a330c89185cb0bbe176c2e98a3706be0db450a8a0706660c8c11b82430aba28b2802d1230bbe174c2ad912b047e0cac8029131059644ce51b836d140d44c6898835b06da2dd2898cafb06be2ad2802c5db0b9644ac12582590aba156c2ef85d3047e0cac8978aef22460afc16d9005068d44be2ed85cb049609642ae912d16d940161c290050db544b61658a2ca257156c89185df0ba60c9489582cb146e44b4503512b8bbe174c192912322562ad45ba912d86da35ba895c5df0ba60c948918d6f06be0d6c57d51238bbe174c5a38a0f05960b14584837d225a156c8958325224544ae2e585db225544b62e585db198244ae12582590aba2cf2894c5a32209449e1b18aa8a24b406c177512395520d8c6b7512184e61afc3ae86b3223f319488ec5650b4142a688490a921c2353288dc5fd0a06190288cc2d905dd445e6c7844f1b3544568848380a22700fc03c511183e60cfc19c8c1915360bbc887c6d30df21dac7cf510d85de442e36986f90ed6186a884c2bb220f0ab405751058b360142854c55b0bbe174c15f80af057643841c090a9064d43f616d836d068d40f6071903ca1e70aec80ec45b0b4d1dce3ba877320393ece7d98c228a13110422f845b08c2142482280df1b8e36f42688cc88a1305d42848cca8e2f0afc05782bb0702411c87990fb057e02bc15d90390bbe174c180832706fa0e0c2ad908b220242bc87e80d3016a035c06f91050b4e117c22d84611a4e33246e38dbd1b5e40cc1de84d10d6e1d0c38b8416a20b31746a0808d2207116c0685101852a0a5c68850fd8ab60b0c363875d0d6642bc84590fd044e43fe2b285a2a1fb42bc65b85a70882118482281b91a5143ee15f80af05760e04854c2330b4542160338d431a7a42a40de9084a1f30ef400b50f786260e0285fc0e1217d31e663c8cb5031a315a879d0f321eb0aec87050db80de436a879c2bf015d436e1898158992f436c64b506b81220acc13e81d320d543c60ec856f045143be05e90eda13640ca875c75d0d65199e3ae8666a1d3019c05e909d02a9439e3ba86daa1cb16dc2da8dcaa1c715a42b78db4a1c343841be505583b24152870c3330701437e3128093085231a42188daea193036c6125055a19240ca328cb730b362dd2326c1d900d209bc35d86bd0c9a194436186b120aa0b0a86ed01b0c3133c612e85b519e1436e0da8cb4a1b316dc6be50d78bbe174c82e832707014356691856f1b55434e3b78670a1a3349c8268c5aa19f0c0481940af80a216c405750cd80ae02a2865c08900d2076463290c984de1ac4863c76f0d79426e84d86b2a18b07141da50c380d23192860c6770eda19ba85fc08d009a02a285ec62b0c52013402781b0a09b115c8265091889e114c6d5465b8e1a02f432d86808cb31abc35b864d0cb2198c38590908cab195485dc67b017942e605e86770cf6193432a86630e0e42468488078a16f1d7438350b5850609e2859c6b70e861c2a857c06900d63482855c223207f074c13e503799da40fc6c04c6583b2088a057c6c500a2319405790369aab0ef41fb40af9a2a355469a81d9015e0a9403490af0ca21ac485550af8d7a09ba826c08d0c4a4132843c19d039141861de84ad07f940de632808d0d8a345402890af1aaa34d485980cf206e421c830503783b20a9403490372155429e2cd8bf2a06f156c65e90a7054a01a435986550cf602f40dc8cd9206e358a859c6c51a2a01446328d551a6a076404690af214e0a9403486250bbe176c2e9837d07020ccc18083270442156c3598cbd0caa19ec05e85811ab215bc5a1817517d9355604690a71a2a0a9403482b304f20a0c1be838104fa0ccc18081d304be098411086b70cb210243858d551ab20ee4858c56f07ed42be0438089197a34d481782b3005e09f2830d0a7054a01a405e867b0caa1acc856906119b142b603482212066074c69a82b304f94186180906106f5421e843907919b142ae11190958ade3562632cc6506f63364830c3931a993196362805120c2357c68a9071208e34d40ec82a500d20c0411086b30caa19ec632909519b1429e2298d58a12b318404286251f62358c22a80bd01aa1034619508d81e242062a081d098cb1894632855b197a06e46b18fb119b1418668a9071208e34d40ec82a500d20c0411086b30caa19ec630808501b2112405e8c650ab632f40dc8d6320c233622adc08f0ab5418604284490d621944388903708ba356c6ac83bd083140de3128d078a6a147a632c5df0ba60c9c64f8333037a0df466c8d63018614d40e846c580a2)) (q (ReplayFast.packedGroup 6 0x1194078845b22ea34fc62e809301aa00e4068809905263f2a8b6c45109a2021c314862522d6024c22f8429085a00cc1db83bf087e45b4071916f01a20ad46a0516b80ca34fc6de809110da0ad406e916aa2e345c48ba8cd4a2ef0a4c2d3517588b645ce15a85a6a2e31344314862519ce024c22f8429085a00cc1db83bf087e02548b6916f18ba0ad413e516f810e419e06e9066a2db0a4c14c80d104fa039469a516b84fa348c0f082a322d3340c895c0bd007a44aa8b3cdd3095a32ca5e3c5dd0ba612e43128d391936350c6a484ad0c762f1a8b2cc71209a371a8b1cc75209a37328a0cd931b22319c268914098bb350c62e8d4109a2413469f5161868605fa8afc065000e01da8aeccbd1a6d1a0634080bca2b70d0c1385159995e134465546538eba194a8abd0591a720a846cd4d8b885a453c1df8d8a8e6b422c3129157166e05fc07f8734a2af333c1a18c9b1a8618ec2568512a2a301948a851558bba13ec2e984b90c4a2cdc59584d122a712b46555059853e41628a8c0bd229f19dc3b6866300ca444a8a6c42d1a7d452e8278d80a2930a7c1a19147802a09ca85cc0652171451625690e8a12342446dc844b1b89450e33b80bca28341346c7513f800a01e289ed0cd053234e289dc1d9209144e62288d8ca26f44dc15282a71a3544de69882a31b3544d66879133807a01e2898c70707ed44be05e912b8cee1db43318078a253189469c8d3f0c7613445f751278ade3192891c63b06862d1a824d04904452d9e2ed85d30b022d0a581c00700f11d6e3b8875b0b8d2b963128ae506b60d8c59b4ab18c4a2ac45b3836d160544561a18370a223019403e5105894e149428e50fb8aca16aa87acd4904fe343a870c0652085433614f82951aa14306032803f00ed41661538d4880eb019403a87430d6e0884008800520b101d6032866b0d1a01d281dc4552075426e84d822695cb1894572835f154942a63a986e8a0ff35441818c9ea0db0ab41c04cfb99f634d4048906c999f41fc667427f83c209fa84bc06f096a056a83fc3431a9140160db808720091bfe3ae86fea0fb0784146507985523442838c6ed0e190a06046828104f1415615785a6a00b0dc40bc86eb0e861a827e5d0c10179332633c80bc8caf0d0c05e865702f1331e69a83431aa132f6048886c9973221c1c5427f812209fc13d4c838bb6174c2be4c5580ca035404b807715f7199c3394a9b88fa13f426a4a73855a0df24d0c08904d925661af83849243128c20946dd8ee21b72480c71f0ceb1bb433a48eb811a039414390cc910f1aec379486d83ce0ac413e48698ec62484539811f13411d8e3b1811d024a27423b1c959024e240239accaf0c7632ca32fc65f0e4d1cbe7eb85288e4717cc30c47178eee1b6e3b887348d771d943b146518cfe02f2326c72f0e9a1dea284c7710e450d7616c82f0830f1944326835d0a12061c670418984ba365a0c3c7170a12156c65280671aa218940c4818720f200bc01881050316319c641808501ae010404b86710cde1dbc3b686790d761b6c13e80cf05260ad42168d9b1b1e16dc2278d91017a3ec40de8d928db7319c0428d511a720a5413781d903ae346c67f82391add14262ad862b0c4e1b6c436850910d20eb41d8833920f20a441048b3d110e2a6c57d82d92221221e59e836d15dd21b638b862b0bbe174c1958325046241f411c8333051223aa36dc7170c56177c2e9838311d61a441958325046241f4802435d8c9a330c436835d0d230e0c8989127168d0d763268cc310da14243288cbd053218ac3138869075a0d7465c908b110e0a2465b825103b2308c13780db06d71aec7e582c286bb189c31586510c9a330c436886907620eb419c835d197a0a64312826b05620ad465b8ccf00d2415462a88ed1536261457d82d906d60c0c1a585b70db633243ba8fb10d22332c22a904501b6059a62ac625198d21b61ae80c30ca232f43268cc30532177c2e98301046232dc1918333066e0cbc436826b056a32d46678cbd0c4a074482a8c55198e2dd282acccf197a18945a38cc78c76332c7d8909698ab0d7c54d898518320b641a586db0eea1b2c3af82f11f4204945ee84bb177d23ae5078a3706be2852436c0691972422c82a435d8c9a1944436835d196d21b666187170c56189c83e888710da283c51b835f142a0ccc1d6486d8c5621b2443ccc30c561424436c28904723302434d131161114268998a0e86bb194438b864d0c56189c10d835d07060eb41d883330a111c5e3158091011a0a34402450980d2194465e864d19860a64312871710d2210c57d884515c6331c357876d0d860b0c06980df01a233242848fb1199e18ec66548698e2e19443268cc30c560db41818a3711d6324c0ac802f04fa0a241048c0e8e2f19443268cc30c56283c4348aa90606324c0ac802f04fa0a241048b3c86bb32dc3288cbd0c9a330c14c862b196a0d745a38a0f10da21ac5848363198e1acc3ae86bf04e232e413e81e10522038c0e480a716290d7665a864d0e2e01bc65b8651197a330c1ae80d301be035c0e88cc918aa0234235435da2620c040348299110e0d7c1ae88ef198e1adc3a1867f20e223b405e5071888203442d380f1199e11246644cc780d2331a443c069110e0b0c363875d0d66331e8198221207e32e238bccb71986177c2e98c930656) (ReplayFast.packedGroup 6 0xfc06d912e813b05cc049862502ee033c216803305260dcc154827b013a45b606d80dd18c345e48268d5e813b008c3128173012610b41df8429207606e40438065017a19dc3b68663222618ec8a7904d168e021c03280bd0cee1db43378171013a16c4630514f8c5210fc053916d13e5444e03291131b510dce01183731a9105de0b98023207606e404380650c4a31740bb8cbd1a7a416405e91711f5e453c69d5171997a350481d80870372019482c80bd0cfe1d0c3aa8d490c76167c2b38d47048644262db8d3498bb024c06980db01aa037462e827d004e034422b8d5f050231ba0bbc02306b244dc3128173012640ec0dc808700ca02f433b876d0cde05dc31d837304f209f4019842b221245b60b88b46a24700e404d510980ca02f433b876d0cde02747da80a713e53ed662d8c69182b15bc85c43738c76008c2e985db0b0234f4688856f182905de04980870c4a352413e803303c210ac6878fb5007a026c63a417389a205dc88484d106e634fc0118172a243129c0af4373804605dc26882a91ab616c46e2417782ee008c2688dc5207606e40438065224234fc15083732246363c8b680bd0cf219ec3b7875d0d7a1acc8c79188a2db036c8b88ce6a24734fc1a1863b10ea21cc8b680d086e7008c2688dc5224234fc150903b0372021c0328373017a036c6738d5b20ca448c6c7518d8c762d1a840c3a31af10dce01184d11b8a448469f82a102ee19ec3ae86b306e6363c1c083011b46463c69143738cfa1d4c37480c51b8a0a840dc83430c760dcc1c1908119cd45a66e285db0ba64642890c02309a2371481d81b9010e45a406d80d51ab60a04635417780461344890918d1a7e05dc884d1091b1d46462c090d5168946366de8dc50552462a890c4d11b7a03740118dc5207606e40438065224245a469f82a1017a19e433d876f0eba1af4359918900e246346c7918f8d8a4194673518d9b7a37141a1863b10ea034467380ef231716dc6ad51898542348c8c48d8f07020c046d151899a4607641508087068609b28b4c065012221b413e8d2303c20a948b451218046118a6d1c065206505de2688173a2463712011c08700ca1894011817702e6024c22f917b085a36c46a183bf1b4600fc8908dc7209a31c406a918305260ae469481d9230b09b403c86bf8cce1afa890c08700ca037422285a705260aec6c981b7225d05ce0bb8023010e01940b9845b230a0a4c15c82b51a5244846a1506780ca419a8c2d01d02e545f606d844b217105ce0bb8dbf010e01946e380dd088605cc067829305720aec15a8d291b26350c0ec81b720cd05ce0b985a69aab110c0328d54a26301941fb417382ee36fc6e380c91b620ef48be8d9302e6350c89891852125461e81990ff0cb144c60bb8dbf077a110c03291311b7e110c06e808700ca1c1c3ae867b017a0a548bfcd6321df4194676417387020c041be8dc701ba021c032886d04fa34a40e981e11a1200f403c86630eda192c00b817321dd45f60bb8db1077a032422180dd010e01940db8b251a860a7c89fc0bd0cf61d743839131a1fe0fda592c06510da09f469481e1054644ac684417782ee119459282b505720abc14980cf018e13440dc8023010e189489f904d085a0edc8aa917900ca16842b2913122423482898c06508a21954898517981b60354630513180ca44c28aac1b9010e019462e8d3d01aa00e4228912ea27f0ad415c8293019e019469f91211a4544ee06d84510ad642e2890c1d9224105de59282bb0526033c06384d10c4a05dc6c68d8f1b2210b41db916e82ef2c9415c82af0526033c06384d10372021c3128177227e10b41db911d0372021c89d8d5f1b5e036c22890b8a27706e4043806501ba111c8b7913b1a4144fe0328dbd1a46037422381d920cf44748244b25a03a169c0119067227e13440dc80870c52174c31385dd0882117c6d58d8f22fe36f41c084b922b2455406e830101fe12b427f90e9164a0a542a39171a0ca356a89fc4d10372169c04380c90882117c6c78dbd1a7e0df406e886d04f2348c83582cb1ab5419e80e9066a1f3024413e8027227d419e8c18177053e13440dc8023010e01946de80dd088e02f433b86790eda1dbc33186bd1b7a037487c417789a206e4043862502ee419c049845f005210b28b6c0f119cd44fe315809104f209f406881e122f943e687c826ca273129c0ad50f980ca44fa833c4d10372021c0bb917b1a7a45b48b841779b7a111c8b5402382ea05dc0119067057643e46c95067a1f2364c676905d1b01008e0b88175010e0194011906708ca45e414982bb228244e406a80391f96025a8a6c02901a1419e01180870c5218948a6809308be10a421683b7077e10fc04a917905260aec8a090671b1945e68c1914d804613446c782bb19ce41746bc402389a218941a19179004e008c01480cb019a09f48a65185a1ee3602877cdc7010e110c8c28d43053a43ba8c2cdc70886021c048827920d60b2c6b150f9810e0d0c6a1809110da0ad48bd827d1a5236fc0e981e10546342401e90f9203a371a87cc06501ba110c05e86790ede193c87c8db0a307117c2d3517f9b1e0aec8bf51818576169a8bfd0f71af145e6268834322f234f48bd8daaa2fb039c148517b81220ad413e80330c4a117c2165179868613440b88175010e0194228917122da))) (q (q (ReplayFast.packedGroup 6 0x19405e867b0eba1c1c31283bd02de318406791338a46129c1fa4d038a62349a630c0910cee1db4331806504fa07848998cf682df0ef40488065017a19ec3ae87070c4a15bc1fe84a70a46033c13e81d32091025e048808700ca02f4154827f050209f40e980970cee1db43378087224631a204bc08700ca02f433c876f0c9e19dc3b6866f02de00f462c8d2318b60ef404b4c5980ca31820b7c6790ede193c33b876d0cde021c0328d0318b20ef401c809782de025a8a6c2a7010e06dc03280bd0cf61d743838d3f1a2234f40328625077a15bc1fe8d55094e350422c8522a297008c81b8dc521223524048886d06b244dc0db808700ca02f433b867b0eda1d743318707216a36e28a3c4a721d142d61de90b4a283116489ac5310a3d42d604880650c4a0fd403c84a7007200f42918c751a1e033c85a51078cf61d743598d49012221b46988359226e019487a82a903aa09f41108027005e0c041818159196540de230903721df0ae42d35037857a42c486f903680eb0c0c03a50dfa1a236ac69e844322ea36ba868c44b088a34fc8ba8dbca1630a641518d14a06f11840db808700ca02f433d875d0e0e1acc81b8d3d21560ad487d50ab80ca348469e8091056a42aa81bc62508c2148c253806518ba372e1de83f49a7714c46a04c5d9a7e45d48b542bd88c241520bbc0ff013b0c0c8744023804602740bb8db1057a31740b98d930dd240dc84946e99ba61ba41508453010e01940ec8c618ade41220b9cc5d010e06dc1a1817298bb035406e916482e7374c1508db108a6019405e86770eda19bc62e8d630b6e371c826817298bb374c6d884530542019405e867b0eba1c1c3598c5d0cf21dbc35e8c612262159c1218dd098c30a848a34c5d9ba60a846d8845300ca176c2e98d290b0207642b7822910ce0fec1808303094e057c65742bd804602746e981771b62114c04980871a8621b469482a50ade317415e8d93036e318262ec09d1a8605dc06d8c5d0552358a630d0b91b6105de011809d1ba6176c2e9817701b603546768d6318e241946c982811a860d0c6d88c610aee37442b38b4298c309646c04b459a52374c2ed85d31b621d562c0859f8ade2d0a140c2a9050105de04e8dbf02ee167c6c946e99a52452c362459f8046027487780ae857b0194048886d056634a413e838106fa0a940e9830107060884357876d0d860b0c8bf4177804602746e9844f010e01940db82a7017a19e43b786bd02ee32f48ad8d4282ef008c04e8dd3089e021c0db8065054e02f433c876f0d7a34a40bb8d4304e70d0c0ec827282ef02740118dd3089e021c0db8065054e02f40bb85b11ac505de33b876d0cde027404382a9050205ce8918c7082df05bc00b409d804605cc04e82bd02ee167c06a80dd22820adc3aa86c48b3f02740118173057a05dc1b982a1207606e40438065017a19dc3b6866f0b3e1b146a885b7224645022cfc023013a05cc15e817706e60aac6cd85af1b22413c6be41778372021c1a18177055645b40bb82ab0b3d05de038809302ee034c06d80d501ba03448b184570c76357c37480dd012601c406980d108ae36bc06d8d5f13df159c1218dca8dd3176c2e98b45048615da0bbc29f02ee167e8c6859e88df11bc068459fa0760a7c03280bd0cee1db43378d6b0b3e16fc6c482471bad167e891916282ef46346cd903b00ca02f433e87530dd219dc3b687190cc601c46dc8dcd02ee0dd418090b90aca08d40ef9134857b02740b980230b3e0af44f780db01aa03748a082ad18c127be0118173013a167c15e80930c4a033c21683b7052640ec0dc808700ca02f433d875d0e0e441c011837300ca36348588d1a857b024c31280cf085a0edc14985d30bb61604135903b0372021c032835906860af44f780bd01aa037486f91630c762d142b790d093df463433d875d0e0e174c2ed8581207601946988db913de14141fa459f82e645342cf80db01aa03748a08c610eab366c8328cea8b3f0274011914d0b3e1d5481d808703720dcc1508065017a19ec3ae86b3224e02bc68d4755815e36322cfc0232076021c0dc809d229a0dcc1508065017a19ec3ae86b30cee1db438c81731b3634ec0bb808703720a8403280bd0b3e1d5269dd16f1b5d167e2cf91548eab346c69d837c8b3f19fc3a18755054215bc2cf518986020e026cdc0930c4a366a8b7c2a100ca349c6c881d90ade0e041808228a2ab36348a7d06519c945360118173013a06e40438343231a453406a80dd22c5453669881d9053e40ec03290f7817a3ed633c876f0d7a09b26cdc45701e6453421649ef968a15ac6eb82591b1105de27f8466813b008c04e8177197a34e4362906519a905de011809d06e640ec0dc808702ee27bc14982b30552363468d8d510ade036c85c49ef82ee008c04e837302e631744f7913705360a941be8d151a770e4468c49ef8c4a024c13e8033085610b422b82790ba6176c2c0903b0372021c03280bd0cee1db433791231f6a10cc053914f0cab166c5a1817113dd0dce0288d9a82ef02740b98023207606e404380651a92344469c82a506e6317432a817686e7008c6a48d11054a34f40b980930c4a033c21683b722de45520bbc68907020c048428c9b21ee34da04ec1730126008c81d81b9010e01943128177019e0a4c21683bf013a32f41558d3b1a6a) (ReplayFast.packedGroup 6 0x2f433d875d0e0e19e43b7869b0046189433a834302fe2cc407b801301fe15bc1fa9139196519d604381b700ca02f460a9106876f0edc33a8d8ca35f111c6d846758cea0edc0119055229146b603280bd0cee1db43318079000a41228d5c0ef039519d61db8d8d076e008c03286752351144e31d8512a353008c8a4c6251b6236e4634c63b17e519d60db8441010e117c6d58d21054602f433b86790eda1dbc33786bd0e22105c00391491a7a0a0404d8c68876f008c31285db0ba619d482a8581076e10b668d91a306e50ede33a9055226e1114011808702d6019431281b7017a19e433d867d0ede1d743a9869b0e0e1cfc64c84a7076e03bc8d48093085a00a401880d10552056c39a51a98cf61d7438386790ede1c442e985db0b0211140118087235244c48d5841721a9316e688828118b546ae22280230ba6176c2c091a90cf21dbc3888087082e37128d4c625077a0fcc6df8dc50c762fba1dbc44520aa19ec3ae87070046189467a91a9012610b41db90a7226146a622291a9226215bc66951a9877a339a64cc3f507f60edc1de918f21aa371233ac0230c4a176c2e986751a3632648d3c373234b16048d1c56f17d9326606784450046021c22f8d8f077a2c9462ed0ff1aa92c96382876f0e22105a386cc67050234e233ac445010e01940db8675226e02f433b86790eda1dbc38c869b18ba129c5928c990e1a468629284669933033401191a0964b021c0db8065017a19f43a9873f0cf21dbc34d80cf0192008c0b5873522ce2c9413e84ad03a6316464c4c5d8cf61d7438386790ede1a6c33b876d0e3206dc06284450046021c03283f507f6004c0bf817b0686062c23391070a4a15bc0e58cd28ceb06dc06780cd0192111404380650cea129c8d180bd053e0a8c6948d11095a09f464c802f02b51c3606280cd0bbe174c0af81d107460c8a33ac45f036e11140438065234a02f414f82a318ba34441de828107ea316c38686752245469603286790cf61dbc3ae869b0e0e46741fa51a388be033c22286790cf61dbc3ae869b0e0e467487f9130a343056c0db80cf0192021c01780f704fa05fc8cfc34319a946760db8023010e004c1de817f0686317284ec0bd213a054a8cdc62523352c0e05e86770cf61db43ae86630e0e2c0c1fa519b9b223ec46705199888a01942d3829305760ad469c8d1b03b246641fa83b7077a463c6c751998e161d0c35b911d0445325e0b58c9719c234ee18d8380812f32f43128d3b0a3d008e04b80230c4a465e29184c10a3d46463128fb120ca3642681c4530c4a148c25380651a060edc1de918f21aa0fea8c7c6252317024c216515ba0720342681c4530c4a148c253851f00ca0ff42b78d02812f025c011846108b2456c6c880af019e025c011845922b636441be83911af946162db8d50a2ff2d0c2cd8b46a2ab19ec3ae870722aa35528adc097004611842d78372a2ab15bc2db8d1482df2c540b7918a962b0a6c1528d148e3718a404a843b162919c686a8b4284e300e41de80990ce619c43ae876f0e0e1c6c81b40978046189404b80dd04e2456a62bc303155110a622c8dae84e3008c04b80d501ba315c04680db1b3e31d41a180d304e210a4637c07105560342138c02308ba09c262bc62518de3ec462b44298c4a176c2e990550b0210a47d88cf50b3e334a214c4291b99367e3128cd91f62357a63ac62513de3ec466a828118ad27be63782811a811d566a4828118e909c604b80dd01aa036c05a802300ca116423091051b7a357c63783bd050235041a1842904e21dbc38289ef07ed10a62ed85d30eaa349a04bc023012e0a7c1a1919108ba45542148d9f22fe3686224918e9b3f024c312802308ba10b41df8d9f010e34840ec803f00ca4612214d1550046464422e809708a6111421490ef0d5f024c312845d085a0efc1db80310052147c298829f010e01946938da103b200fc03c86630eda192c3578017206603fc1808159195910a604986250046117428f842908da37328cac0930c4a10b41df802908520aac6cd80d101ca3eda8c9c177096a32a28c8c02322aa45946d5802322aa4594221917ea31f43bc6dc518da0aa42428bfc62522b545be7d88ce4a2cb1894220851f089611148b2516d8556169a0bbc1b7010e05da8b2c5311b79458e0328b02a2ab025c14f8087036e019405e86790ede09c635e8343053e021c138514b88c243ba899c5311b99441622c84611b9940de032862507ea44142334097836e008c0438625012e024c22e842d00660efc81b905922f609f4154913322ca36e2899c453088a36a48b19113007e2bec04d50598126189422e851f085234f4222846d1a8140de312845d0a46129c049842d077e0edc019835900ca40dc436917b04fa44dc15480bd0cee19ec3b6875d0cc61c1c889916500ca0fd281bc62508ba024c21683b700ca34f489987070eba19ec05e82932306416204bc023206e42448a582a7036e008c0438065017a19ec3ae8707012e32f469f8d3d229b32f41de913308b24534884d1091a8144ce03286252265453665e84591a8235542b382431a8d025e8a582a7036e008c8a6809722aa008c8b2cd590c4a16dc8adcce51f6236ba8aac091054e021c0db8065017a19ec3ae86b30e0e05bc69190d50446089c0e9801506020c0c13e83fd1956032c890416f810e)) (q (ReplayFast.packedGroup 6 0x362c1db827d03c236a468d8d5119fe0a5c8954da988ca025c011808700ca42c4827916a9b17117c0678097010e019464bd0cd117f464c05e43b7819e025c0438d351a72344414c816da1fe46b204bc3b70556025c220816d117e169c81d88c5a0f236c245fc16d08820aac2258451117e366c8c648bf8c4a371c6de91950a3d05b62208625088a110c8d7851f232a36aa04bc3b7055605b404b81b7192e41948c8919c812f025c8a7809702da0edc1558cbd00e2008c2148da91b2203cc45f80d08dd318946a48d391a8218ec07988c501a110a62148d3d0dd236346d88c918c4a0d0c31d8b368dd336e4138c45b1b5d025e0b683b7055632f401180870c4a09c41c083010636362c82a8051213e03fc64886e90a46025c25382a121d1362e13883b705560e0418d816d197a008c04380651b16014484f8c910dd2116422e8d411b7a0a848274c918ba6177427d84b91921427e13883b705560e0418d816d197a008c0438065195a326c6cd82a11956413e05e8417193219e2648c6251921362e31285d30bba118422d8cdd097232b4648c4ad178509c60b683b7055632f4011808700ca09c42d39157017a19e43b787111b1645340438065076e32f4155816d04e2169c8ab80bd00e2008c3128c9106862cdc42f863b01a203cc6e6427182da0edc65e808700ca09c466e9157017a413c6c884591b25413e33c876f0e2205b466e83b7197a008c043817308b2117420b8dbc99bb118422d8dc684e305b41db82ab197a008c043806504e2455c05e86790ede1c4466e8d8b9b22366c8d84cdd810e019405e80230c4a2c94648c0230c4a31a488342718c4a116c6c88b251a8105b61db82ab00e2008c0438625192233740db8c9720ca03bc8ce80d1011a024c42f8d8d18ce363c0b6827099bb362c1db904f19b9362e1db8d8b1b1a36a665e8da89b1732441db8cbd0046021c03286251b16427c8ab80bd0cf21dbc388914d1b26105c28f91951b1d453633d875d0e0e19e43b787110d360edc65e8023010e019431281730a46147c253919507ea4534009916082e7008c0438d4302e6105c6df4d8b99220edc65e8023010e0194312915d22ae02f433c876f0e2245b420b8d8f0126362a8b6cc91076e0aac65e8071004605ac312916d01de034442f88c50c76333a8b6c3b7197a008c3128cf50c76467c59b515d9922427e8b683b699230edc648904f1aea32441db82ab07020c6c1ac9065192e413c65e8023010e01948d28051213e1ba422e915d054202f433c876f0e22105c67351b387ea004c1de8155195545761db904f22b91ba63748d42a13f008c2e985dd09f612e484f86251785469664883b7209e11846c085dd19220edc15583810636174c23084b908ca419431386290a8e008c3128bf317c6140c5e151638c4a2cdc5968503164545460db8d8c992332446c683b7197a32446d4c0230c4a4692648c3b7192206dc6d44c91876e32f48b191570046021c03280bd192219e43b7871122a2364c22e91b19b1e105e1de8416a2a30edc65e916322ae021c03280bd0cf21dbc34d86770eda198c648802322a20d0c8b8c17f000601e28a8ccbd1a8611748a6c67b0eba1c1c65e9107229a34fa648d163076e32446d4c23f1add32460438065017a19e43b7869b08ca13ec23180c9004618948b88343166e45440be817f0c7636a40c580f701f60efc648842b00ba0f7c09e517188ca45c41db5163876e32f4011862508c246748b191a79b1a46965928d3ca33b06dc0dc8d92a2c7021c032919d017a458c8d2829f1add46961db8cbd22c634da8cec45f076e0aac8c9d0ff2291458e11f83b6a29319ec3ae87070cf21dbc34d8d55226246746c743b7876e44ce156837d072233768328cdca137426c05e4675853a40ca1dbc67500460edc82a9105982a363245fc625117d30561b991631a350ede1db86751b22346c01186250bb6174c22d91a71b1919d61db80230cea110460a9055220a41e6312844120f1441631284410a3e114c8994c15982a40ec6e984532291305622090548ceb19d41db8c15036e021c0329055226e02f433d875d0e0e40fc681862520f3147c2988daea07f1894899851e982b008c31285db0ba611642309105085246946934675876e008c312867520aa30546948d271a6218ec0798b3711862314068834320f130560db808700ca19d482a9137017a008c31285db0ba616048a491a3182919d61db8675226e46a401186250bb6174c2c0903f1a52349c698913f8c762fbc2b3840b1a5940fe0db808700ca02f433d875d0d66033c06480230c4a44fc2b78b3117de0d0c1b6863b1a8640fc114513f836e021c03280bd182b008c3129107164b0d0c5994675819e06dc1db808700ca117c22d8dbd1a4e36bc1de82a3227d0ede60a86751a360edc0118b2520aa0dcc6c691638c4a176c2e991a4964b008c043846108ba36341b98d8f0ade0ef45928d54a06f1c1464cc76f0e2119d633a8c158882111422490551b7119d61db867520aa44dc3128523094e415404381b700ca02f433d875d0e0e1c648c98d208e33019464c4675836e0edc043806508c2117489b80bd0cee19ec3b6875d0e321c1c33a8d211a460ef481b4675810e06dc03280bd0cf21dbc38886770eda198c2e984610bb6160422e80cd004619d46d59163082d19d604381b700ca) (q (ReplayFast.packedGroup 6 0x1b14043806502de025c2168cbd227a02f433c876f0d7a1a6c15c8719117e364422d85ab0aca42e46c648bf8046021c58a4719857232f46a0845b0b56159485c8d3c8e0f008c338c625164910b62168d8d085a3484216807d0d8a021c0328671226e05bc01186250d86429c6dc46c3817a19dc3b686c321360c0457282c2885b01f4362808700ca19c489b80bd0cf61d74359842d0e0e0d0c68d912706e51c1e0118625166510b62e986710bb616040118625085a008c03e8671117e174c2ed85810d8a021c0329137017a19ec3ae87070c4a1c646988d111786340c89f8d289787033c630471980fa19c436291370e32174c2ed8581004618948d1802300fa22fc0438065017a19dc3b6866302de40fc8898dd3227610046eb4719804601f433888bf0ba6176c2c086c5010e019489b80bd0cf21dbc388816f0192033c22c845717861c6413e4bc39a9205cc2b79128917f174c2ed85810c4a349c8d18dcc8ce301f433886c5836e466c8ce46718ce21b1404b90cd0046021c03280bd0cf21dbc34d86bd117e346c58ac34302fe004413648bf8cf61d74359845b00ca447a362c097219a05bc03e8d271b2207640db86c48ce322fc22d917522ee34e40db8670917f05bc03e8d271a8236441518091056a09f40db871983a61b120b7c09702de02bc0b7807d012e43cc6af416f812e05bc6ac47038af22fba0b7c0971aa206dc043806502de35ac15380bd0cf61d7438386790ede1c4403e8d5f004618943818cbd1a6a0edc8a081728e0735ac6af8c5908b2340a0b7c0971ab2025c6a881b700fa357c8ba8bc31a6901f603e8441088a36840b7468986860c0c552416f888a11246dc84410b42176c2e980b78b2215f203ec16f016e01f434446c5810e019405e867b0eba1acc011904504420c0457246898b6e36e20b7c09700fa356205bc07d016e0aec1c0816f062235d20b7c0971ab2460415d83810602021c03284611a4236c414b81b920d602f48768d3c816f01f40118625016e32f48d340b780fa454403e816f0d12021c3628d1b22e60a5c05b8d388d8b021c032807d02de0a6405e86790ede1a6c33b876d0cc61c0c03e86890b4e0ad43384689810e01940678461233a34846c682a3017a19ec3ae86b321fe34840328c65215505be04b8d58816f0764833407d812e008c31285db0ba601f405b86c500a216042db91a31a2902de04b807d004602dc65e8689162a01f405b8cbd0046025c34488bf00fa02dc65e9157010e019405e86790ede1a6c33b876d0cc6008c04b868902de1c0e1a18702816f025c03e80b70046021c03291370e3202f40db918506e51c6689b86250cee19ec3b6875d0cc61c1c3598719094e148c62c85b722ce01bc25380651a62459c03c800504420c040af4c598ba6176c2c086251aa234546b58d6302db18ec2b78bee80fb02dc8c080b721de189403e81b7233a148c253919880fb02dc04b808700ca05b486680bd0cee19e433d876d0ede1d74331869b0e0e1acc38183431a3646b4819807900fa159418080070b560fd406584a7029e057c6524bc3810e019404b90cd017a19ec3ae87070cf21dbc34d826b00461894663885b02fe03dc00980ff07ea44e464f416d812e05b45e190b1052e346a5e1c0b7010e019405e867122f60ad487d91488ce3021c688911d235905b604b8d511a6a45ec6d440b7812e008c05b8cbd02da1b143448671162b06dc45f46718046025c05b8cbd02da1b143449157010e019405e86770cf21db43b786630d3619c43818343117f16dc1b947038046021c03291708d1318946638b328ce334d40b7c5b71a9105b605b80cf08c205b48ce8d3b212505b622f8461016e32f406780970046019431285d30bba05b41c0830106220c6c25c816f0d120a543388bc28d13021c03280bd0cf61d7438386892366360438191528ce3358c2568c9e82df350c69f8c9b077a4214256868f20e20fd20b6c45f019e025c0438065192e117c05b8cbd019e025c04380651a7234d414c88be816f025c05b816f02da06dc1b985b71aa2019468a8d8b0ade19620b6c097016e02bc04b80b702de05b4135808700ca02f42e985db0b02316458a8d291a3634c422e834322aa19c262cc26b012e05bc0118b151a3632446984b15810e019405e86790ede1a6c33b876d0cc6008c0b591ad00f215bc0018373199e05fa1dbcd51192235aa0b7d137162a01420b6c62b012e033c0648465016e0edc13c827d03c20a44019808700ca02f433b867b0eda1d74331870702da3164231816f216a371262cc625085610cc2db9112876f44246a4416d9a2a33ec6b581d518b102de067809700ca11840b680b7037246746948d6306fa0e041c18301076e461c6a143b7819e032413e81d31f9905b62308097010e0edc0b68d291ac60a5c84f416d812e05b41358c5d22020a7468a4c5d82da033c1db83810602117c0438065017a19ec3ae86b30e06368c6914703810e019405e867b0eba1c1c62e416d819e0edc22f80c9012e021c032816d04fa00bc0f0909f215a0a5c6918cf7007a01e4331876d0e063172856c0cf019a025c0328d5b19f60ef401e80790cc61db438183f5094e12b40ad8c9ea13f033c1be838300ca02f433d875d0d6641146c5c0cf07020c0406490ad1a2905b669a8d11052e05b21dbc45f019e032404b808700ca) (ReplayFast.packedGroup 6 0x174c0b7807d030e06dc68d83730b023634882856f02ea2d0a03ec42919860af403e4429857a46720bec4d122b20c0c694416f804605bc3888c3882df05f421481870bbe174c0b7832b06861abc55485d30bb616042cf86911a320e8c584459f860632a42cf8cb28d5f0d0c5548cd3060632a4659856f16cd05f621485df0ba605bc1958d391a22326c18185db0ba634f42c0817d15e910a60c3816f0852177c2e9832b057a1464357871184ae35ba357c5dd0ba60af425c809706861abc38c91590e22348c6d58dbf060612b455147198c4a19c45528b23074624dc0a78ca28e2345642688c571a511c1e20384368d5f17742e984b90c52189c2a386af0d12339a357c625154a458c6948303195d1a262688cec8a33177c2e9832b004618946168c2118723ecc34444298bbe174c1958d391a7e344464d8303193618942e985dd057a34f425c8d43095a1344568416f8d5e05bc0c384290a311ba616480d08a331ba431285191b1e363460a84d10e0e364a28cc5d30bb616041a185191a4636ac2cf8dc48a33189428c8707896a148a28cc3430a322d1c31d8b448a33174c2ed85811b72374c268825b0e0d10a60b786af0e221ba438c80c50c4a10a47d8851903a20e8c12d85d30bb6160439a8d9106e616cc6cb4735868645fc6c4471182de1abc67083430ba6176c2c08cf51686334c2b78ce488c71c440ac442988c6119412d84291b1e36fc6e283430c7645a2214c4291b260d0c5a244298ba6176c2c084d108524414383c625068632445988d310ad6375a374c0230bb6174c6168c39189a0d0c2c0859f187d05be82a82af0046176c2e9816f1846096c39a416f88c21ba407780230e0e05bc62387190d8a0e8c6c0470781de008c620871921021b1626081d082df0abc357816f2116176c2e986c50ede1c14358873b0e0e104439ac57d0b451c6603785df0ba6057c388c25706451c1e26890af088201bc0118625185a30e461f8343077a2cdc383850f094e433c0af47078a060fd2362c4d108821c4436284171b191b1623086c484e71af40118c2d04e630e2374ccb520aa025c357816f211611042308ce119ce33b41a190af0c4e18a42a3862509a21b1459b8b2d0ede140c3828dcb19c91b1635e869b068619da357c023185e095c69b416f82de0a7c14e8d1a82df05bc69c467f89a2360233bc26d002207640bf8d2309a234a2289cc830b4510b6539906d07220c9a1dbc08921d1008e011818682fb35242b78d1082e718ec1818af882df0a8c68840b3a0d2198a04bc45b20a901f60dd81bf195e156c665402380fa034c06d80dd0046025c8bc8cd91abe023405782bb08b641748ad4097a266008e03e80dd01b6008c04b80b302de367c1db8d6282df008c04b86250bb6174c0b9816f06e636341218d970aee159c5f641738046025c882816f8c4a008c59280b380fa036c059809701ba367c0119179011a34d44368c591ab102ce011807d01b6035406e80970166176c2e9875518ea1c340b78071197a0aac6a18d9b0dd210a41218d470aee159c894416f80fa035462d80dd18ea025c3aa8023012e176c2e98581235215bc3128bec816718946af8d91164a27ba04bc07d01b6025c22d90551ab2025c22d905500fa036c0699179011a189401180dd02e635441a1885b01a20ae468a904d1ab602d4058808700ca0ef40598aa520fe057c0ac84a701ee0fd40bf90730e0902ce04b845b20aa01f406e80db02e635441a180230c4a034c8bc808d10b6034415c8d1519b202c4059808700ca177c2e98301064640cc199817d0d6d025e03e80dd01aa036c0118d5f1b2227bc1a18097047e35f204bc2af0c4a176c2e990ff166215f412c8d7c80fb025c03e80af00fa05bc220918080fb008c312842d164a05bc33b903b00fa0dcc2898d928cef05bc33b82b90882169a33bc6af1b1a1abc33b862522de19fc3578db08cff008c04b842d0cee1abc1a186c504d618ac312867e8d8b05bc2268daa82fb1d0c0e486a1031605f2357c677085a05bc220862508a21abc89a8d928d5f05bc228844b00fa025c01183430d8a1abc8b246c584d618ac3128dbf0cff41341468a0c8cef10b403e8d911b5e05bc22090ef00fa112c2288dbd0d5e371a338cae5156110b60b7844100fa10b481d86710cee114c46246778c4a44d46e9467182de40ec03e8dcd1b8e144e2299078885b05bc1388d3d08a2434482c8d4284e311048b941739abe34d415a90f882df025c0b980af02e60aec03e838102de10b414a8513203a0c040438d27063643bc656827119ba03fc0da91448a2705bc216829502e60aec1c0830100fa021c03290330d6e1d0c33f80bd037233742d3442d82de01f40b982bb21e60e04180837d070601946a0809110da09f469381d3052e3f320b9c02302e610b43388d8c885b01f4362808700ca05bc04b842d197a44f405e86790ede1c4433b876d0cde008c2898d91082e363c826912318cd144e3838173885a32f469b8d3d117e10b465e807d1a8234e438c8d490d8a021c032816f012e44f405e867d0ea61cfc33c876f0e221a6c038802302d618ac3128627162a2b9455883b11f621cd40b991210a252c5665e80870c4a0c0418a8bc71936148c07f9146917f10b465e807d1a821b14043806502de025c89e80bd0cf21dbc388802308ae105c69f471980fa))))) (q (q (q (ReplayFast.packedGroup 6 0x5b204bc07d048205ba03ec18700fa025c6c781d302fa189438c8d9309a235bc0118c390b96176c1288189080615848ba862b0c4a0a2451241899b2235440118c390b7e06220e9c09719c105f60118c3902fa09746b7417d86e635442da8d96817b0ad42d54097817a01f4312817d012e3ec413681d321b201f405e817d0c4a025c7d8822304d905d67d8817483a7074c6a6426d9ad637346c48023189a09742df8dd68447074c0ba825d21c9074e0118c331b3e09742d98d6682eb008c2db8c44812f02f403e8023012e31040ba8dc50446356a04bc09702fa02f403e802304e6074c1368c4704e209746c04409804630bc7d98c91188d074e6b184d103a61c1a139d0b1036e021c01185df0ba631346988dd300da03a4034903b09a21c1c338825106020cac6878fc103aa07440c582210a4a1adc3a186a10e8205ec28780f72271025e05e807d004618ac31383ad012e31046ad8dc504ba088e2da8dc2812f189c03e862b075a02f411181d3012e097413682718b6a3742136c62509a231a2111c1d3070642c40db80871a6201a40118c4d208210346e641d39ad6358c268863b004630cc6b58d150c4a176c2e9825d212a1c0a0becce700fa02f43128cd902fa33d48cb84590b6e33aa0bec07d017a05bc67a8ced09a233c438340e180d2088a05ec023017a0ad40708513188205d612e8d7881c318ac03e80bd01220ad413c827d03c20a4407080e3004e42c40db808704e2034422d8461215e144c0ba817d04ba19fc383417d856a008c6168fb3211243fc3614175804630cc0ba8d6281c3339c03e80bd0c56024415a827904fa078414881d3004e05bc07080d108b642bc6698087036e42c4231867b0eba1acc87f822282eb134412e8706817b01f485881b7010e008c315862502ea31046918d3f00d207641a18ce704da02f42308fb108120a241288d78817b008c62083431a4601a46ad90b1036e021c6df82730ede19e405e8dbd08b605f205ec0df088e02f2139c0870d361af433b426d9a7e356c3158625051a31ac06b8a0d04da284c35e876f0cf202f42838dbf1f6236f42228daa82fb176c2e9840e82eb05d40be8689081a18947d8807d2162021c0118c2d0a323ecc03481d904e61dbc35886e50d3e433c338469f80de0d0c0db808707064454180815901ee05fc34f87530d8209b2344c45b0046176c2e98c2f081f103c388467d8a82072a0bec17508b6189489a817c8ca719f405e417d80fa05bc66a83430d12172c31285db0e0e100c1288561165d05d603e862b02ea194c68883430d5e05f4230871b08120a241288d188e3718ac314828d0876282a0bec17d1a511abe669865380fa05d431286530d5e1c662308d068813013404680e90c52176c2e980ad086e1024388c57d0b411abe03490b1036e1c441a181d902fa371c221871882fb1abc026808d01d218ac31484d10e0e0944144817c8e33021c6b180df21ed1c4669a8d431a821344383825d0b7e351a357c62b0c520a3421d86af0686282a386c4d114191c1e31585df0ba6189c19183ad0ce11abe315828d0c4a350c2688a188ca701f48588069036e021c66a834303b23ed4231cceb088602f406f8cd888530134140c0e1011a18a40bec707015905d685881b7010e008c6168c45185e30cc03480df08860d0c0ec90f682e73f3c6eb416f804630920b6c67f0ce101f6666816f04d605b4386827f19fe010c68d806900fa445c1b98d8f010e44dc04882a904fa074c6c683bd0ade05cc65280ff036a005c327876f0cf21c1405e906101b2466c6c94173804630e40b78091055210a413e416d836e021c03e816f01220aa413e80270bbe176c2e9858102da0cac0b9869102ea348c6558dc521aa0c0c57a41758c520a0421d809104fe0aa413e8027010e06dc0ba85d30bb6160485781d304d605f4562846304ae3462231c62908760c0c6298ca90e3615bc1b68b9c82fb021c6598dcd0eaa43d46dc80ff0ca505ce2ef85d3010e06dc0b6832b00fa176c2c0817d1a4632ac6e290d502e636fa0bec16f01220aa413e802704fe0a0413c807d010e06dc0ba85d304b605b42ef832b08c605f435744638ba6176c2c0862508c634c46908d291a5a13442b38ae088c717742e984b90c4a118c5708ad121c6459c6dc446389a2374c8718af482eb424485781750d22025a0b6c5d300fa4244857816f01220aa413e802f004e0a0413f85df02da1a4423181748d2303cc2cfc45901a105b603e816f01220aa413e8429012f174c2ed8581004618946168c4d187e3ecc0b68c4680fb05bc04882a904fa0a0401186290bbe174c2ee80970876167c230807d199633146618c23196e10a41958c9309720c0c2568abc80fb05bc2cf84610c520a0404b843b01220aa413e80230c4a174c2ee807d1872363c6c98d8d0852134465284b9095a2e122cfc2a90b4d01f6043807d012e05bc04882a904fa0a0413f826b215e0af486f81750852167c6918cab1b5636f46358dbf05460c0c07f84ad01b243a22cfc2bd0ba6177c19590af010e0a0404b8091055209f40e9827904fe167c07f869109a21abe16586708d23371c6d88d0918e2194e1de804301b2026c00b86530ce5167e314843b0c4a45645888b9106da2afa214c02f004e177c2e9846282eb008c6168c451852306c151804301b23f2c04d416f8bb6) (ReplayFast.packedGroup 6 0xd22632c3eb0949318630884b898bb140c2944c5b869a083417f4c5985ae0d8c1844c57869a18e262ac34d05f5314e1f585188dbf1b7c7f4835c989b13ec2704c4b838a0eba623c7470a4d31162978fd70c3531061f0843e987f1d1c3a485090d76125c2e0861a986730cc1784c39826a129261bc5530aa200d2619c5c30c35137e24184de985f17dc616c61b1853221c1c34c25826e0bf20c9c12703250d2e16c834a98470b2c1d64c21810e02140c84c1b8d76186a60ac47909ad2fbe1598380978f01a438590b7209642ec00680e09787023407180d0972318dc21b4b8580b202aa5b3d0d30e092d161de8b3787ee2cc605980788b3f03c42cf46c180ce12b43608fc502a919be342866e965b00fc592c0db00f12c5627981b29623042c0ac4b098216060a57dc0c50186169a572c1bb06060542570c105032e060a55ec0d9008a026a558c66300f10e8607783a1210d067e0d0819f0e1d2aa61cb81d0954b068c31c4a73807a01e2528c5590bcd0e861d083a301de40f40ce8055050e02ac3aa84f50bda27ca512c4f70c71286683883f48caf022414f8656941b0d5417c4a0ba0a603824f9c3a9074218e24f7c14109ee06ba4ddd053044124de2ea85128e971d2c11248c585c20be245fc53703a10e761ce863890db00e403b885b95f602623bac2af05a51dc61c883788edf0b2c85f476d80de03423b2c0d5007201da3aec4f50c711d661a181b702f11d5e15686908eab04f40a1810705f11d4e1dc83f48ea3118439f474d85763efa3a5d0b307f50d1616c83448e870bbc36686f107091d0625681548e7f0aec2d4473b805e086239ac12d03f600d2396c4b502bd1c9e18090e88e3f078c10c471b80f2414c31147198cce01e2388c5ef0bd20d02387c5430c711c362b586e721851c1e1dc83f68e070f847f08fd486d702240eb836a8e0303c40e546bf8d7e01e21e1c69b070d0f061e183c10bcd1bf60dc86a08df30aec1bf46f78daa1b2a376c67f0a4d0ca60ad861106450c8619085d906511bae11386e7a1660fda004c08b00110dae14a836a8dcb021485246e380d2412236cc06921351b4e045917c8cb301ac32c44178116105a0bbc2a302ed1b0e03590f08d83113483046bd810a3152277c4f709dd1ade22291308d67021489146af80463eca03cc06500f101ee032807a80ef019403b4179810e05e2110c0690441026e042809a84df0224137417b810e05ea0bfc08702fd0fe603583f887ef01ac1fb4419811610621fac06b07e90ff603583fc87f701ac1fd422580d20892114c0690451089e034822682ab019c0aa415380ce054a0a8c06702a1026604280988837022c20d46ad8eca1cb2354c7650db11a963b886a48d431db48a146298eda18a234fc76d0e1d1a6e37c86f68d331be437146978df21b4a344c6f90d2d19fe3a6874a8cf71d3439346798e9a1aa233bc7570ea1171e3ba85c68ceb1bb438f46718dda1c0232ac7530e7d005e3b780168c9f1dbc37e464b8ede1ab22e3c7590b8d005e32780168c53192c00b4371868606dc14f83708c4701a433a456381fe019c828456181223f7a212c093084902b604680ac8abb17ac2ae42fd8bde0bf2213c093084d10ae049842a846b01c411a427d812209f213bc09104ed09e6048827884f7024413d44e18c4a1382271c62509c5139631284e489bf189426f415f80de057a055c08d015502a604680a882bb01bc0ae415b80de056a2afc5eb0ac5156e2f5855e8a3317ac2b044a58bda129217dc5ef05f50bfe2f782fe85f317bc17c45138bd2188a0c2c08f0309060e0478182809b1054026450780e23e62231c023188d10b60118c408853008c61f440f804630ca204c0231859100e0118c208767008c61143ab804630e21b9c02318950dae1b5826e857b01bc82d42818c9218e20d5c76314a105660378158835306ac31b81a884e70d4c1444271874e18e2136ce43031a39b2111d0a30d79074e29b8fbc831314d40e541878a6a07320bec51f0a42122427241758e861baa0b7c2a300d206dc88a816f206505ce3178637075905be359875d0dcd01461d986310755013603e85df0ba601342ad842c809b01f4156837d009a0b2c823404d82e601f42e9816f20ca18ac31485db009a06bc0c38175057a1604028862502fa45fc0b8865513e505d60c382ad0c4a176c2e9825b0a2615e4028817509a205f65f9859b17d905d66948d431ba20a742b490ca809b03ac03e9039055a0234068804d20f601f2026c04d011a02b4234842882e7025c0b7c07d055a0e441be416d8eda1a6204bc023186d01f603e816b030d01f6011807d012e308c1228cc0812f01f4011816d012e01f465e862b02de05cc0ba8249048a08ec1448d7902fa452c0c486251f6243646c441899ace35ac2d98d9e82fb0d0c312870d1b0105d60b9834302de025c03e8cbd004605d40be8189047230da0c4c62b0c4a0a24506417d8046452c7d94175804630cc3128c4d02ea10220b9c07d197a008c61782451a6d05be03e8241004608fc61b4097812e01f4011816d987209146b7409799ce05bc206816d00fa025c0b78cbd19aa0d0c1248245047618ac2e582890c4e174c311817d0bb615dc14085db0b961574314843b22fe05ca0bec04f009a42f463c89ba82db01f415c80970c4e18ac1d8816f21de11842d18233048a)) (q (ReplayFast.packedGroup 6 0x146a6bcc39303a122be0ea8db8907b03040e88f928663165c198433b8cba0d72198c4c509923ed46bc88af029e3e440b08dd10182074419d846500da009400c8413079620f47e4833110713f2623b900d093120f60128019066220f2457cf911af23ed40b0833b08ca01b445784c90826226c1e585290d9e126a59bc015000a2cda7dacdd101820744066806f0a423ac27c8cdd11f210cc61988141066e3e4a6bccd791f323744065837f019a13143d185210f7e1e641b18f6e9ba30cfc6e886450b2e144c3038fb50f723dec0388fc91e893f7e1e7864f0cc93f36331906907e93d4e5b380989ba3165c322833b08ca01b47e084c50992104c1e5833f0a2617c43038fb51ef63d4c6e88fc98ad63e226e8c841114622cc23b814f1ba13f0630583351ab10cc630583311b8d1d0e16b87429f7b0b541ac832a9f6b033430485209f67193c1e64f9380de3d440368dea9f1f009400c813d06aa05027a8ce6502c23aaa6efc2290d1605523dac0c103a20d440e5474580da37d219dc745019a131429087b500de3d4419d8f991f6a21043f888b2867703342628521018201bc19d833f03a23ac219dc61f019a131429087450f6a3d44264806d004a00647c78f91066a0cec7de8141029e377c44d812510353e460668521018201b40e88df49f1f0304012801902c20cfc0e88e71067a05027a9c0c100e201bc0368025003237f475f81611e8a39fc7878141067607427a8c0cd019601c42b285a91f1e3d447a685671ea53e3e7c98f8f0ad23e427c9c56b0ade3e4a3dac62108163e0a3a2cfb30f6a1efc2fd85270e8a3e8c7dfc59b0c793ece7d987b90b0e1eda7dec071107a20ec42588410bfa15fc2938599195b32b43a24fb5819a032c03886070b4e15fa7d9c0cd0f6a1efc6bc8f990f323ed46ac86090a423ef41ac8fb29f7b3dbc1b6879c9f6b1e643da87bf0f460d8c7d9cffd0ddb1bb43bd4f99819601c403783210c1635641be4d798f7e187c6bc4edf86c63ff41c28e6d8d361df26bcc07100da0cf46b583370f2a1e8c3cc82d706c617fc32087770efa1b3434d82ef1af20e12657c357195d390e36682f09af307cc15f82628e671ccc6bc4e3f90a62044092879c9ba713b431c4dd1895e3fb424a4dcd829e21026e5c21318d60be26e3c07100de0b841934dc580e2153c2be4dc38e561d126dfc4771b7a3fb47f24dbd824a405a334c6690e12457c1fa4db9852e1b8a6d8c65901c136be2f085e503e136ae0ea8da9854a038238cc4670e321c726d1c0c503a134ee15b8d3a9b43031406185aa9b3f10cc1df84249b3713440bf4d97836a03fc0aa4d93878e179a6c8c29d0451363e02e84a307e136360cd81429b1706ec0aa4d89985218726becd7d1b1223f409289cc9b13047409389549afb24744ce811f14dd35e63c687a7024e1e52399c7330f9204943ec4733823e047440a419189aa1ccc0c84d758c22179a6b7c6471f9134de2e085c31a6d151e27985469ad70cfc6ac47fd8a9e1ff26b3c2e502620bf26b1c357014e0a326afc3d707d200d26adc6071ab319142894d439a8620126a8c08d0122084c1474d43811a024416582050515349e10282fe9417282c03c48198e5612ba404c11f202d1ff62c48fd48feb0d3417c47f1829e3b323f6c6450b2e144a3e3cfa30c7d1e4e27c843a84e3206419f88090fea349c3f8833904e21e4c27b87c68f271fb43c982db0ffa04946a1427186721fb43c982db0bf209c43fe8d47824a2192138c3390bda1f1c1a8827113dd1f1e19c87ed0f260b6c6a387c690cb442c17847f5811a02443fa82cb10ca3536104828a9a930b5c08e82f09a8f04746a1d10f05e135061b68fa89a631d8436691189033031c049838100f91f6e23c84968f9b024c04784e91a611ea63e687db0f2e049c3d447db823e047440c47cd8f1e1f3409287da9a7f18147f94d3d8cf6405a69cc605029e047c2578fed092d34de24b8d3585e21a5c39449ef811a00ac00d808f13de06a2698c48309c934a60468091051d2026404808d012234a4404834f011a0244125828c9a530b2c1454d2186a63482693c34f011a02446914b4588962d12691c2cb05193486102828e9a3702340478edf1cce063471f4d159fde1de262bc5ef18ad34463b48f9e9a1f1bdc1844d098bf20b6c1ad8ffa99370d3c64d4d078c6e0ed20f7c059015907b60f681ef0bcd340e36d87470a51106e22583bd07fa40dc20d4cff8a6a148267dc06903aa18a2227c44f077a15bc1fe4cf7811611343504cf5854606fc85d4cf183aa07d2676c5fb0c7d33ae07780d08ee71dcc3af4ce798523e7a38bc71709a9339607880e31c5933862228b3107f5337602d814099b3190c31c4cd5836a03fc0bc4cd3898a0d02667c0170cc93336033909c9997017c01a4cc78c1e179a111c2950586088c4d0426f852a075c1374cc588a6159c1fb4cc382160572660c2e106aa0bea65bc2b306f132d607280ac99673fa437941a1875e068431c4caf89f2029c0d94cad9f4618f264fc477193d32ae2818ca9a23632962948ca38cfe1dea64fd11b092e1c943bc4c9b85960ed264bc20505f1324e3228638830712242704143820a060a09fc143003a04fa648c3e11fa9320e352874698f311842d44c7581ce11ca638c0a7052131ae2f1851898d311dc284849498cf120c252434986be) (ReplayFast.packedGroup 6 0x11f48b884d4a39f17f423e85050e2e19028e6c509202d472e16b91c9824a0bc239dc05b0e7545d619f91749a07340c7cb4cad995a14a28e3c4091ff2364a8e2c4ff0a0625728e1c387196732cc17851c18d9a1a4a8b8d171095d11be234846ea37f13f429446ad88fa13f43568a9a9a6b049469a51bd835a06bc8ddc05502813e9e7d3861aa37316548dbc20d0ab546d6099821705f946ce2038264a363140c7df51af89f612e28d4cd5f1fa9469e11c857ca34b164c6b55143824a450a213c45d084d468e09287daa33f18342be519d845e15f2836c60f0af9409e2fc902720d93f667ec861a998f17ac2a78cc6a3371654648519988ba14826dfc5031b7d2be62f985f90bea2be28cbc47d1fc929e653c8a8b09fa2a0253cc50309fe29e28cac06d018203342398412a32702fc0e889eea323023c04681b0a31f07440d7518d835a06c407181d0a23b447421e5187855209da8c2c3c9006945fe2ca8fd4a2fb0efc213517b8be621927dac5030dda3ed27d2c5031f4945e61f287fca2ef163c28951758b1e356a356c7370d5a3f928b9c3bf085545c63568736a22f13fc88b516f823a43ba8b6c2410af545ae28284ff179542f636690bca2d342fc21f51678a0a2f228b2c72f0c3507f62a981fd0ab92e762f985f51739458e274848300be458602d84a4a2bf3f64391474386c61d0a8aec2bf071544ae8958616a2b7049424b5159824a34da8abc0e30151455608f8924a2a717242e68576a2a334d424d514f8a0618f28a6c2d70c06171a8a5c60f064d45262a791478c1e398a892d1251f3d443616b910ca28b02540ca51439a6a36f28a0c7290d1205a289fc3370a25364e16b82ee878b0f146c9513d88be034289dc1271a6d44e615f82889cc708cc2be4d379a6e398a877c36321dd44de2ea8fd4a007140c80151358c1a15da1e1c3c30ef944ce1048288a24b0b5c89251318d9a44a2895c7610db63e5a894c35d05e20b5c55350d5869e4352893c57f0c35448e0978034a2431a940ca511f8c7a16bc293511da316115c21f4fd78a523f5c30b51178a062f0261cc4f507da30e288ac5f31835444e1998320a21f0d3c649510b820a04ea884c36319cd417682e838a869705ac1a55107806200840a05105805e40b2179c2d705e544061f0842899b317a466c50ff9972186a87cc5ff06c618fa87bc3c7231543d607881ae83d707ac1a2501b86ba406c39150f387c21ff2878c59b0b0a3ea2731c61b0ec21b342848e62a1df19747fa502f859640ba7dfc5fb1f7d2dce2cd8b72a1db166c5de4905824e0494482457f8afe1d82872c48b0bcd438e245815718c1437e659838aa1b73e8c20450d98b9218e2814c4772051435e813849a992717a46494ca98a060d7c65450d585960a42868c58b0ab940a62fb90289ff73fec7cf50c98b3633b284ec56b1f49422e104855ea0b308242ae502f84120a42805c5910af53e462ca855e9cc7402c24b4d9b9cde16f4731471981ba1c6239ac20b0e69195e0db86568dcb035c37245718bf615c2334c0dd0cd133d60348cf499c3037467046c1837a1b0269cc5f721392aa60778aa899e3010c04d4c5b80d24162436c1b91b351c9e01e8cf08d87036404c46b3855a33aa2eec4771a7110b606c886c882f112c20b42a185421b0a1d3c543074d10a627c8f9088130d8c7fe44038672316a1d9c0d50d65013601380cb04fa0094817908b00de01b420183b301fe10a40148625019a462c216844b009a01c420482970bba118c29184a7036a01f486b90c90e4e0e026a8c3531aa1433e2b78db0a19b021c044834aa197118415a80d0a18717dc8138dbca17b045c17a50b58b2e35aa859c1c50a8d42c62f1857ca15f036c6d850ad8bca0c9a855c3930d89429e1dc83f8a14b117c05e4db1966e36c26c8c1d91b21428e1ad8e669677161459d509f8b0a301a84ec4770961305e30085f70bfa305a84dc0390d7942563df8fa90f79424e0ea82a30441424624184e0a113155c01a4fa58be63e9431e456183ce1582843c04b079d421622e84dd0a3d420608590da9b970d4c6e545a383be08d22d0c5a1019e168a83fce831bba093473a4d6f839635bc0e44da98ade36a283dc4f50949173e2e785c9097141e60cc80aaa0db11e424a46618cc218f2835c6b101c10e9e1d38feca0cf14c4267851a830b13740c250618bd635ba82ec67f0de9416e0de84ad02a505460de815080eb06ec03a453f86be103a29cc5390a7d416604481d9002d41567ea8e0f8bc21292357c5a91c1d14fe29f86388bbb13ec066806f00da00a401285dd0ba61894201918f205e12e425686af115541463318076873b0e941ce504d83aa08822b8c59b0ae1412603785e10baa12e2820c59b06c633b234bc7290d2e0bd281fc5e50bb212e281dc0cb0c8e0dfa3c4c45100c606f42568789199b036c14b86a1199a198c0018076a07307643714773853a430a207c7730e450136036804d081d40de2fc90dd1fe940ce01280190bde17b40a0404d819a01c40368029231e0134216500da2160d727fdc7610d9a3fd20eec1dd03b6171a7f9c54f0ab93fbe64c86b080eb0a8c03a457f8d9a0bd22bdc57f0baa15ea7f6c0c103a13f2601c90429dc3003c1fe4e419dc206347204c6582c239aa240c48109ea31927dac5f30c793e46053843e9ba30c0c1c34db98906))) (q (q (ReplayFast.packedGroup 6 0x231c444884706c632aa444c5f10c1e237c2b78cac8c3f1aa4304833119d91826354888919da182425588c70182009400c84c90c3e05040e88f930ef133b645b86110c1a237c25e8cec91131aa446384a71cf612ac30588c70a06212c25380c100de07443bc814f0c3e3aaa3d1c8c711120cc4304888d0a0621da354c4ab004a006430a92750f461aa443b8611097a0d040a0883c8d5312ac93a86a9118e140c446527783e6098a93ac5f124e7231c938c61b0ed61a6c1c5926f8ed219fc2de852ea4db165441f526990ee0d8c41d4853a04a19841538f0f1e5237d487f8453213a42ba373c45303aa1b9a354c8c70be24592255c8c710a61aa42559269117249ae3978fa0a4d31aa493484ab0cc2166403886a90c2a214c8058612a4d312ac354807100de444c1ac9024a4cf1b7476e4a9b82e22a6a080c10101f2125a932c2d72469498e91a87dc9dbb0b641a344ab8956231c35488530be2175c4558edd1172218416c8779246a21943ee8117024a13b444d8891894a0f7c4484edd918e140c3548853115612ac2ea85d71f421d84366850910e644641ae81f3022e3b743f284ed113222a47e983cb0a322362930cfa10ec214243668dbd115213a49308117113312941ef8898a4c30d744394edd823a1de240cc595104912ae46388531036033403785211056140c2558ed70f2a053c7bd8333101912ae4638853103620ac28180cd0a421aa4038806f09563afc40c87230ed219fc463881b18ba20aa40cc81b1056140c3ca814f101a19843078567104d12ae2f88071213a209c307880d103212ac76e85830af616643304edd80de164476e509d8ade427240cd025060620647d0525f80de0c0c76646a990a6231c3548829103649761988503105523363ad86d706151aa635488cd10a6133274ac16b21f9233642988c7009a030401280190662187c45581410ef21ed67c987b5039613b464948ab918e233428184ff11551de63df85030f551aa626488531d2a0ccc42387bd05ae22dc423814f118e17c403888f11cf6184c2c8857b0b3218f43bc86a90612496e1b6886e9d2b214c45b88c7019a032c037852111e239ec76687bd029e211c30788df0b52166c7c54e7b91e2140c45b4d419076140c4254853897a1834308860910a6237c676c829114e009400c87bd0282049442388f1019601c4437838106ba0db43658e7b1d2a3e8c2b78cec90a7183430885f110a6209c30d875f1f4620ac406881106da4322429c61110a620e48ac879890a717c430688530c361d8436688a323961ee2429c2d70b0a496c454859b1a82214a92dc5f10c361d8436682f1024a1eea92cc611065e371a92bc0711e7e12b47a2525582c237da929c07100de49462f185d5064d2ac601e8cfb1561493e20284a4a49b03740b34ccf999e01e2925c0ab05214926038806f0c1e41b42f1832aa48f183c6e35245856a47ae0f6827ca05f0d3c8174669888a19a28e9c0a723d546d62c891d2a1670d548da4cf18c8e42ca06bc0d719e1488e2739222a3c713b48f150df8206056a84cc067213106861a881a08dcf15bc3738da8859f437c1ae42c7859e0b1c0684d359b7a0b6469a5243823a0d7264bc353192d4906093835ca47f0d4c31c50198bee406291ec0f1220548ee8108feb06b948e66148618a46f0b6491ac11d10c93fc623c811f092e3fc48105233855e33aa659ccb323ed48c627f8ffca31f023c046918ea45f0234049843ca45b023c04984e482af055c193522b8bae176408a43dd8aa20f747ea52298bc617541925227a0e619922bac5750bcd2c561a881c51629249e1af8926a3f30fbc8fc520b8aa608042ae516b818607425f2c05d02812f168b58bc517c9305e9058b7697b7305c5ed5225910e0e22911c515030548867a88deaa43f0fac21f521d87ba12142525105a20a09da8c7c0bf231d4856049921493ff0d8c1af89fea437116429051e38302478a90cc2a904f1485e0be84e28d870114361427b83c209ea90ac3bf0069484e07c8152a4230acc13e520f82b60c9a32ec65d05dd401614f9004a41b466427250058686401262cc5ff18b1482e5a4835b15f947de1af83869aeb0b846ba432986520c828f7d1ef23ed48261558578a40f00ec03b5205864e480e08785e6a403030c1be50e58c2243928ffc55d0bc615442a982fd025b04b401a51fd85c60b9401a51f986aa0f748fc51fb85ce47ea8f2c07101964792187c30f0bcd47ee17480349f4f17cc7d346618be61982666c069199947e609b91f4a3ef2c2c1b68ab6978b140c5e251f59ace0bf41718034919b233446184fd11711e4e0538792a3e71794191493d86b624f28e2d1c512ce14144af497192e247c627e896496032c041b68aaea3df0d8c1af8aaa99b31aa43bc410989e63362083c1070212179a8f6c125200547ae27c843c90c321842818856a3d334c439151e786be43228f2c06f06fa0c828f1c48f09c12f6e2fa8bdaa3c308241474fe38a0a3f8a8efc64718ad47761b183849fc711f47f151db89f642ca31fce6d0c7d1c5e2fe850508fa1c5c31e51d9818a148a8b8d171092d401607d9004a1131554844519d8aae46721ecc3d90949475e2fe814f0812193632684aea22b446c88a8778903320643af51d583f6082c01a51d38c1e08cc8e8c5550af945c608b833905f52406480846689ab) (ReplayFast.packedGroup 6 0x2442c18805205e416410482570baa0a3c3188513018e0de401682351092222c43888e106b63daa6ffce411cd5353646a8d4d100916ae06380c90b5600b411a8e130ad637fa768c14f0a0a3b42940c2450af9353604680911a9942c62ec90b089cf139c2724dff818e03242d480c7005a08d46ff856711b9148e064851f0986148a691c08d012220141a78d2298470d3c611527f846615f42f1832284e30ccc1384e139c2615a46fd4e0f806600c4175492b89ea0fac7078c528403154c1008c528c7f0d7c31f91f68f470d7c3d191f691ef244c495812711ed398e2e685c91cc549f62c28a92a4f7137428d527981ba036c6ae42ef98de15e20edc1d503b60bba93bc1d5044943762fc90dd1b2549d603d80b30f69499e059807aa4c310cc1f84f5381b23d4c3da525f8376484a860c0dd218148e62fc9238a4bb17ac2f485ed1771274e4e981251345496e0ac802f046949361448a2ca49317ac2f691c58b0a2ed24b8d1c512e225d289cc60f06553e6e7a38ecf06063dc21c2c35b1f360e141359138944b17b41ab8a24a4671184919513f8c1644fa913c34104c147ce01c88529fb7036c06f8df29e2b037478a464d8bee13f47ed46418bfa193432051c388c246028cbc4f70949450619788c4a25f024415a923ca21b18d431981ac9ed73dac2b58f3aa1a30a8c11350cf88420f22857c5d723e5427614b856b1bcd42462b582a30dd53ba604480871dd141ae22990cea05700fc1dd8fdf2027035403c500f856a09f27f6c333046609827f2c02f0275054e07f81529f7f03fc0bd4f2986a206ba758c1ed04ed3a7e74f84ad1d3539ee1de844b07ed0d1e16d83468447075c1114d15853a3452738cf3f06063daa2c3c54f0b0e1572736c10b02b5396602781409cab03a40e84de7978e0fdc213c00f002a1b8a1e3c3c709ca13842ad83bf084d35e62a790d09a2b316c8354ced824a390a02fc05f043124de19e820d19da0be431889370ab933b62f1855c878f178427084e5078e109a656d141093531d627a843e91570d344554aa5a2ea0cfc2c98fc10a0e0982461c32d202522ae19688c49133037c22390449123017c90a488d886231d2444c297215d21fe2ff8d151ff921de0e581c909e227ca430c1a51549214e032912e8fdb05ec91380768f6b112c1de83f4830b042c0c2438f87360e3c31c4741837a1d023d1d2670de11de627490908d530d442f68a248c4317e493b910c8c3f03046bc45c78e0646522a4c5f720190dbe28c87b6866b12ac463807100de0cd42a48fa10ebe3e8c2e3882b0a06446c33083590b320dbc406832b0bc616047df882686df171c46383350a9220ac3ca85031f421d7c395836f0b8a3f922e3c3350a9212ac2e3861f0d52231c7d0875f1f46185426691b11f421dac34d85f700e201bc42587bf066622341c383590656179416a92350c422192354c8c71f421dac34d80cd0a421de41998fed0d52238c4468591070e0d6492446a98bee01c403685030cc21664354885310fd1de66a0884b108219842cc86a88c3f0b5c30f836f866a231c2a485030cc216647d0875f1f460334290806f00da0dbc3548fbf0f711aa6038900a86df3e843af8fa322360dbc28186610ed219fc34a86d50bee053c1858de71dae42742298db1249a14b230fc3350a92187c3df463d8dfe0f3a30fcfa10ebe1cac2fb8615029e133430f92611156465c461461f88ea120c45584ae8b8f231c7d0875f1f461854066852100de187c2e384cd0f7e053c76688ab0906498230fc8c70bee1854066852100e201bc30f884b099a0c9c43985e505aa1efc80692350c43045c3f284f71131187e7d0875f1f4601c40378503223619847bd8f4506b2166484e8321201621022e3c0710a061aa488d4549866a206c2a48117117217cc80688568a930cd445c8549118e1cbc80445498c2a22ac266848309d2224219ac335116e15240128019099205022a4c3350f560cd445b881b0a920494264889a8a930cd445b83311156206c45c80cd0a4212ac2a485c70fda0cd445c881b0956033429088b7066222ac2a4833f0b8f20ec16b887724d2470a2a4c331066e0304038806f1f260c8419381cb0c3e0d642f284ed10c213840b5902a866b231c19a925d10510cd631e87790956231c038806f066a181416b814f0f460cc428184c9115211dc0928dbd1cae396472a87210c42171c2a4856d0afa238a3d1c779066a231c44488f0866b18f43bc80cd0a4212ac463806f066a39ec42387b50f4632b41998ecc995b01b40b083331c151e8e3a288f10bfa01c40378e991cfe1e8c1c98cad06551d1603787448f6b030403781d10e8b1d1473881611d610cd646383311156350419a833710790cd602680c1066a1ed231ec8c7004a00640a0863d099239ea31ec779022e12ac463807100de0cc447888290bfa2224423886f06ba1b2c7d1911b0c7a0d642cc832b0bc616047df88de995b01c42f1886f06ba1b2c7d1863d0b3215bc2c088de911320a416b814f24b61fc62fe8d1522351e8e03787a30fe2211a3d1c82911e201c40378321064e0d6416a900f22351de646387bd0ef20cc2354d25f1e89187e16c88608c1339b48fb44ab8d52182430f80cd094e148479484ab1fd91aa625586090c3e03342538521018201c435481d11e1d1aa630f860906621aa447884ab0f46)) (q (ReplayFast.packedGroup 6 0x38bc7148e41052603dc017827d1c3e0a7c71283811a760c043608e1483af39041498025005600bc068827d1c3e075c4c345738ae615d2720ce1d053a387c1498e39805e09f2709c1bf10f60c4c71241f7854a12b42b781f69bff0a7c70f4ddf8aca1adc7144d4d88920a9c85d4d2f855e440a691c6b920ea41c433183f7000e01ea690c25b22d9347e8258d909a370374661485f90be3762687c40b1c6133de181856b095a424400a874a83870a940e14ccb81b6330e70c82291bb132ce06d911098af12b41fd4c1796b238825b0c87d1c612d6611f8e22965703744294ab381de1db2509c4430776106247fc2410b6e3882114c2290e1b091471142299c52387442f8e310ad6101c71383b90e1a38bc22883f70e16412c3b98e1f11fe388c12882571c3608a471048ff90be38c420688ff1c59282e12c8e2284530ad404880e900da44bc716887501a100460dd80670606282c85d90e921d600441144a0b801600346ef4a0985260aac1568e1d1c4a076418181f784521a2c6cb41d783ae37640748e1883af075c069803d00f2199432581f693ff03bc70c49f7821a480a4f7d05300f1273e71983910df1241e25384ad120d238615b8c51189e00bc08888e10bce4394306823491c300bc15b857311c208d24e1d06911c2141c714856507f5267e3b88e22930f388c11c8e1a911f223c70d493d81120a7c85d4931a0a6089a1e0c3c119951c3603680e9080e389c2068e291c5a0ee422284111c62006c47f846101a20a4c15a82b91c3e1c3470e4929896a39b243ac1d5052e037c230845f1c5e38ac045844500d624a438590b7209642ec11081bd03720c0443a8e1492530ef420883f70ad638c2407c06b1c42037c01e80790cc641a483a880f1c3a0a5c0ea88d5044238cc180846108be38bc7158cf70f6a06f40dc84a71c2a330c70b480f9c42037c01e80790cc641a422089290aca2204719846108be38bc715808b0f6a129c2568e1524b639b418d8e171c4a06dc40749299aaa38ac22f89278b6e38ca484c0e919ca376401e8904920f057470a490581ba01e247fc5b31c6523ce18a8e2291df0ef420b8713216e3312470c3111c4523760449038917722ec46ac0df0f670a9483541c38ad2070c3d948bb9bb2223e1288e22838700040068a0a830b1d4471281b70376385c70a818503864212445c2391c45220671088810b6638c2440c29b01be41ac70e887d848e388a43dc1590216057c70b81b910f312d471748759622385a438cda91c51217e12e8e2290b315bc1dc845307f91b7e36f8edc909f2bcc5b8835b168121364268ab306da2c12426c36306be2a9a41ac9ff14120d6c50948338f4224f44a345a38b4609a23d0c7a1126120be8f78c1690473e7c579481f96b2270c0938a5c9027204c40f898b024a261a40fc11d023e27da409c90911e6049c483480f8532214a3f3c3b919891f566ea8db30ade34aa3e0c0590bd617b41df92608f670a948d647ad8f5a15a42b58db68f5b34bc2b38d1e8f53004c1fa47a591fe273c092899e8f43249c494451f920a45544d240c98a3e0324068439f8a6203c41cf81d08f372b3c590835b16b51e5e5958adb06b62d823c7d05d0a511bde62b8351027d148e09b85228037235400d88048a9f08cc133401b841235e400d858511b9148e1aa84f72321138e1068d78887702340488d20861313d41f5922e84db024c046843a819318940648093011e485a0bec5d90bc615da00dc01b011a024469088048037153c00d88e880470584743401b861200ac011815904da348c06380bf0036023c1bc84e30276072429186f702fa3a8468d81610f1d1bde00d802b027620bc43a87c111161f9a291c08f1cb5138e0638d2300460de4184802b02b209b4046801b011e1ea40d4811702821f3429184bf0dee21d442688bb0f820d6c0a78ea0861300ac011826d1a46023400d808f09c61ea40d4811706120502271c7a5102602fc015801b011e04ec0e487d5023a396a0bec35f06c620ca011c26d0b06348c01180c9018e024c047860b227e0cdc470927f0c5e190c2d3817d09c61e5c46e88ef012602340418091011e166c7758ef11de638e477a829f06ce112c06a91f28f2f023c447888110fa21ec2cd84ff1ded09b62c18d23018e0234015801b011e09b43d489ef035218c408b8141227e0de43e68523097e0c2437b884d105e1f0445d887505b60d6c1ae8605029e343a37bc6f7005605643d0883310b2217c1b18ed08def00ac0ac86f70f2e1ecc3cd87ad06ba141486d86ca8def1bdc3e9880e8def0d7c3e988231da2207a184c8130f4a20d4427888f05b20d7437b85ff06da0c2425f814f10f11ea669187a88fa70b6465947a9817e132c0e8426d9a4602fc0e4826d09921ea2136c01b005604ec049808d011e1f4c6ff826d018e02340168e191cca035401c8337168a15942b582351cbd1f4e00d802b0276160c3c78d4d10e21f4a6a6c02b1f820cfc0ac8f5090e3031c6a6837910e13536048833711c23a041a18e8690e321c40488e6091c3031c1be488b817e0244047818b023a072472d8e6110e30d0c733454f9a9a153c2c188711f8223a2438c8d50a9e160c47480c7017e0234048913f0c62478416945ab8b0645222a7c8d50b0616ac2a790591009212606380bf05a516ae46a8d4d109216ac46e4849811a) (q (ReplayFast.packedGroup 6 0x15940eb86d882eb05fc71081871c3a01a470a830302e905fe0bf8e33004a00ac157863b068627fc068434382fe38cc0348e15036a021c714806703ae110422f84610d0238ac717907109150a860bf8e3300d238540da80871c52019c0eb8e2119960d0c34090710542117c2308e2b1c5e122e1de84ad07e90a860bf8e331c4207dc015802505410d0e71081f702fe38cc012802b08820a866d080d084471d44717417583ee332c017822302ea15d2111ce29004a00ac44741f7999605fc71981871c3a01a470a81b51c52075c07b8031019e0aec15a8e251c3e0c0c1a1822311de05d20bfc1871c3a01a470a81b51c52075c2b78453091605fc7108ccb0aee0c0c3ab8e2482ff122c0678e29030e38742b780691c2a06d407b82a9055a387c71281d914120d0c18181f7094e0a842bb8e2f0d62346c8398e2d20ce05fa245ce29030e38742b780691c2a122c3488ccb06e23884360c303133e3892348ce2908a6061c70e856f00d238540da808700ce075c3288681209641c42bb86911c4221c46d48dd9002a00141fe814f20851a460348e15030e38747118e2908a606d40eb808700ce1944825856f049636ac70d45779c52114c0348e15036a075c04381871c3a15bc36c448b9c52114c0c38e1d0ade01a470a81b5010e075c18086d906e338a40348e1501ee009401580d31a360344716845908ae38bc3608e2a830f38a40348e1501ee0094015802f030e0dc40698d1b199638b471082ab18de34bc348823508ae38cc7178301048638ac71885670d810dc60b5818706e201a470a81b5010e38a40eb848b1c66388c12382451c6237642b390b88917021c0348e15036a075c033816b030e0dc43298fc31c5203dc01782b9046a0c043a08e2f08c20a7a1b8ce2900d20094015802f0882114c2288e331c5e0ae411a80d105d20454247848b23b1061e2bb8b6082eb38a40348e15010e06d407b81d721d212b471780670ca205d466490730eb20dc40c58383030e38622bbc16b1c5201a4012802b0b0615dc15c8835111f110422280d110db339470c483580d205ac2c18577057218ec2b280691c2a06d40438e2903ae388c12290b91bb115de915817d0aee178408a4757855a0acc7108e1f1996237237cc6f91c491c360348e15004a00ac3ab80f31c4a31bc1818e1c8df30e4c37c469d83ae141c70f808910a5195632a80788d172c9432ac005044114463458d90863f2d6470e42238d3a43ac0ec80ed86060882034ce2901da0c7c71982b91c3a01a415a8e1f03b2075c1578e2101c215ac71882bb1c4a188c71183010216385c1a18ccb04a6386c1458835044501a6076831f1c660ae470e80690216385c15d8e25056a387c1a182af1c42332c28880cf010e075c07b80310d6243ac83988ef21750c7e32a86b101da0c7c71082ab1c3a0aa443646558216385c076831f1c420ab471282a91c3e0d0c1558e1d03b2075c86389a0863f38a432a8e1d0e2a3764032810b1c2e03b415b8e250562387c1a18ccb018603dc229865703160c7c1c181c91c310c7e66582230b6a0c7a32acccb0caa38bc22a870c90e3332c2b788af111d1c3628880690216385c04381d7217642dc328904b1c5215bc6d486d9002a0c041fe84a702bd19563868ccb0a22042c70b808703ae38a42b7865490db387c0ec88708a2303b4061810b1c2e075c012802b016206e40db8e2f1c3238943a68229056e38cc6ec8e1d20d638a2076ce2910da38cc01580250a2203440768e1d03ae38640698dff845241ac6ec486d8a22169a32ac6d906021cb2288ce2901da38742888e391c3e1104034810b1c2e021c0eb86551c66118422f8e2f1c5606e4268904e8cab0764220810b1c2e075c6d4856f0d72237483881b90caa38bc1de845d1c5514462888e251a3638b438a8dd901b6388470c839721191c561148e188cab11041fb45118216385c07b802f0a221954841886d08c2117c38a8e2e90db195484185110c76042c70b80ed1c3a00bc43685651c5215d40db81d701ee00c41a188dd11df05fc22584cf231638aa436c5a50a211c56715886d068615d232ac5110216385c0db808703ae03b470e80690c76194c22086b5005e16942b287730ae918ee012802b01a6346c068845b1c5914460858e17036e03dc012802b1c6623bc0698d1b01a238b422c84571c5238bc715863b09a2144438a84168a23346c71684591c5e115c71584d1016a420c32a817b0a22062c2928fc71c3123be719810b1c2e06dc0768e1d00d2075c017827d1c3e07641a189a1010e075c8638cc90e1b114c71440ed91e603b218dc45311fe376444082432172159c71840ed9c52313c628810f021a00bc11a85731c66042c70b81d701da1c346ec831b1a36036c7168e2108ae11641218e2b1c5e38c426888ee8aeb09f470f431b8e1a0c6c6ec40ed989e3144087810d005e08d42b98e33004a00ac06885751bb223fc0768e2c8aeb00ac01280d101a6043c086802f046a042c70b81d706350c7e718823d1c350c6e6278c510ae638cc2298565010e21ec85c429f8e82055471784a70a4214d470c41d79c82075c719829b182d075e720829301ee00bc0eb846108be38a47178e2b053e08d4180831b1c2a12b43a08fc50f690c6e0178e4105260a7c11a8c51189e043c18f831b1c4a49146ff429f83ae159422f8e2b08c2) (ReplayFast.packedGroup 6 0x27638a8dd9056201bc0388e1502223874714809d056621041818e251c46092c70d803d00f2198c14f89ce85670ac438a8dd900e2387408883010566386c1258e22813b1c546ec82b100e2387403781110b0642c404e83010c1e0c9c1258e1b056749dc01e89ee813b388c158809d01961dc204ec7151bb201c470e8e29022238941518db1088a388c716809d1c310ac618f82b11c661c546ec82a5022238a42298db08563006c38a8dd900d20abc71680d11a36117c7148e2b1aaa1c2c8258b45007a386c11b8e1d0ee609fc70f42a9a12e38ba114c4450e0d05567148e1d02aa386c154892682ab0a5c0358d1b0882004445d8e3308be11847158e2f01160ef40aa8de70ca21a8485d856b2096198c85b8e3107ea241c18086550915055600881bd1c32385411481551bb21ed43859071209619b40fb865485530afc0678875101e3762150c0d300f10a7e83a90691b52005466241f7860205620ebd0a5011638aa0c2c15b02b212cc25b830e82eb282c71841558022044e253815a822338646658e211a3638b4711809d87464232034c0f31a5d00460188e2902ea385c008844108a2112c18d8e2e80233864008809d1c660ff40fb8e2f05420a7c0888e1d1c5201a470a806703ae00940158229246637647108b0302261c2c838904b0cda1a2c0a59110822738a40888e1d0056009404e8e3303ee38bc9198e2104523764444856500d238540eb8067053e004415083fd1606118406887b5030a38aa04ec01103ee38bc71481111c3a0a840eb8dff1c31004614f81111c3a38a40348e1503ae02740aa81131c6615bc0088e25055a0acc7108e1f0b6e1dcc71686b920e2113c42c8e2b1f5e389a0aac0cf053e044470e81f71c5e38a40348e1501ee02c468d8ccb1c5a388438682af055205547198e1f0d1a15bc68f4113853e044470e80691c2a075c07b82bb056a389470f81bb06060eda04ec29f022238740fb8e2f02ea385c0348e1503ae03dc26e8e2b0116044c1588e33057638940dd809c856305d470b81f71c5e137471584cf053e044470e8e290ade106a089c0cf053e07dc71780691c2a03dc0588d1b199638b4710870d02aa1a1c64c8112853f044470e81f71c5e38a4253829f1a36332c1508e2d1c42033c298870d055e0aa428d8e331c3e15bc6c88fef02250a7e71480691c2a129c0888e1d03ee38bc012802b053e06ec70c8e25045214d42ba8dd91c660ac42cf8e2d11aa388467583971b450ac60678cfe853f0ac40348e150222387414f814f060215dc7128e2900ce075c85d866706e2044470e80691c2a019c0eb88dd0dc6387c0ea8cb71c3609fc1c190451c410dc62b5911110be38c214fc1f71c5e0a7c1b88e3307fa118487d85728aef38a40348e150222387403381d706060a7c1fe90bb0cce43ac2b9856b1c62424c32a848b1c3515ce0eb81110db23872245c2551bb10dc60888e1d1c52075c2b786d9056307dc71781751c2e00c40458e2b08ba0ac214fc1f71c5e05d470b8031019e0a7c045831b9c560ac626e918a853f044470e80691c2a019c0eb90bb21d60a7c71982b50c46387a14fce2903ae15bc113411182223862089c1751c2e38a426784dd082e38aa088c2291bb2044415582b91c66030c0fb8e2f02ea385c7148189110206047d88e2c822307dc71781751c2e044c08880691c2a075c07b8025005600bc6288c4f05420a7c1588e330ae60ff4230823501a20c0487481bb1c3238944708521038e0df2158c2b111fe37647148b5911010a7e15881f71c5e0a840ba8e171c5201a470a81d7094e0dc40a6829f1c66386429a85111c56022c18d429f80d238541b8814d029e07dc71782a11c52019c0eb80f707fa11843298fc3053d0dc66618e2900d2385425382b103ee38bc15081d701ee00bc24583710376386471285751c66418c440457588c233fa288c45d24f5122e0fb8e2f02ea385c04580011c5601dc22e84dd0cda146c33a91a086e3019c84c868121c20c048388007046a159435b42b183ee38bc012802b1c5a167c70c42a1804a00ac0698d1b01a2116471641f783ee38741508ccb182d0a8615082b1060200bc0fb8e1d056e08d45f78e1f011215940348e15037a38a403381d70d0241c462b42b183ee387415082b700d238540de8e29095a075c07b82b121d2022465e8e1e856338a4665863b06e238842458e32854307dc70e8e29004a00ac15082b101a6346c6658e2d1c4234bc1558e3306e2122e2b382431c610ac67128e2901ee01a470a82a10e8242840fb8e1d037a12b403381d721d224f470f82b107f90a860fb8e1d00d238540de8e29095a075c1808b591c42388c66582450472376470d803d00f219b434e885320e2159477041f78542388471485751c6615bc28880691c2a07dc24583708a2338a40348e1501ee0aa41568e1f1c4a0c0c28887408aeb0a8471080691c2a06f471484ad03ae03dc157863b07fa43a4245c3010d81109e1cb837887fb00bc0448574868715bc0bf42a1999607de0348e15037a38a425681d7005e05fc2b78e3303ee02248078e1e83ef01a470a81d7037a388c71484ad01ee43a418083030df238620bfcbc7084e0ff20bac02b02fe38840fb802519960d0c0688e2902ea061e222886c82eb05d4712817f1c4207dc8c48087030e38740348e15036a05fc7108ccb0542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19406a8fc88e2b434c06b470d86520562375c4530ade1baa383cb5b024e271237cc32f027d1b8e07781d08db318946e9421b84360afc1304461829e1182369c5931f810ade15b823483b3076468a46c1829e3b1235bd021190646fa34ec2db0eb51a46698900887db01ac1f6468d81ea15e2345c35f22351a1e7968f3106063ada340c2d1076919d609a84a32309196e2f182e905ce46a232ac11d024a26fa2acc30f0ab23f9c00f813a8ca703bc43b465187c2157a31dc7770dba1b6c811461f803e00bc09e4577818607222bac2f719b915ce3d28573023e049c48f457392ae047453844dd85462caa26cc905088a3f320d7c1af00aa06b225bcb310f6912ce7ea85512239122e1a9821323e9118608e816323823fd2227d1ef15f9106e22f8d9e87fb2f1460243ed8fce114c32d43b7986e156a1d8c35b24710e7e6c98ff921f10dc6635903086870fb483d43258c5e10fa167c11d059d0c7e119900a863718740b186950ed10c5e1a9820522810c3e018802102750c3608f812513350ad615a89cb023a29aa15ac11f024a2662159c09300e20ae489e42b18126117406842a989fa340a150c46d1f6d088e7658e8d02c23822110cfc70a4107de2eb85e50649078632383511895077e14e88dc830f17bc91f417f86aa30920bac3ff232d055616b8ced2031044e108813905f9044607380a881eb178c2ea832281c308246bc40d3888e06fc350403785760342008c43322e5003e3d0883306c60db4499400d86a20ec2005c34d1185000e02c921480033864000800301de388414c8e25052a387c14d8e33052e387405d80e11c2a38a400586631386129c25685751c5d002e00180ef1c42000414b8e1d1212261a000c0011c52061c00140018002388c70c83932402000a000c00302ea000c06987151bb201940708e151c4a06ec00090bb21d61a84331800b1c3a0c0c345400b8016038470a8e2503761c546ec80650006034c00086a10cc6003c713800d006e00f470d81df0006030c06087151bb2004411a8565242a38ac3698e28801b038470a8e2503761c546ec80650006034c00086a10cc605fa000ce2501c2385400180c100220224045800d1c3e38ac0008e1b03c22244713800f0cc641d4076888b1c39003e00187151bb202744364001857e038470a8e250376000c06987151bb207cc70c8ce500023874181811104c6101471340018006002c70c8ce50e2a37640448e1f001e0004069850700f2198c8348dde8017389400181131c3a0554436808b1c56000c0438e170016000418080e11c2a1c542328b5901ea05fc33186851b16129c71487411c5e075e29a851082ff1c546ec82a1000505d64ff8e2082ab038470a81bb0006034c38a8dd900ca1a84331817502aa0274713417590da000a0aac0e11c2a06ec38a8dd90006034c06080bf002231446278e23061a0c5c0aa8e1b007a214a0aac1df0781044e18080e11c2a38940dd800301a61c546ec8e1901de3884714829f000200344dd8b24822300fc04e88530cc6003483a822081c3000c4ff8e291c42044c70e82970222129c0aa866320d241d40ba81d701c200541fc41758222129c0aa866320d238840898e1d052e41d40088e2d088a0fd400a81f70441055600881591c42044c70e8111094e0c0443c82970e2a376400184511c323394482868b000e286435c4113802223cc0ac4003800638a2088c01102b5027601f89048007004404e80b9000502760aa8e2d0e2a376404e8ccb0222387414b81d71b61000e0018113000601bc0bf844b02ea38aa0bfc1551c5a02740888e1d052e332c0bf81d78ad6343a0bac1551c5a423c0aa8e2d013a044470e82970e2a3764665906b1c66343c15a856b1c3e1dcc35c907520e2198c1fc80071649000e0aa8e2d013a044470e82970e2a37646658e151c4605d42b281d71c66343c00d8db10da611447158e2f1c3214dc11180031c4a187c3a640038606434435a90751f86198c6c580031649088e0aa8e2d0a6e129c0e9851109b20e7c0d8818883af1c546ec809d0222387414b8ccb20d505d670a809d0222387414b87151bb2332c03281751c6615bc229834311b61b8c36c86a1000a053c828417582aa38b404e81111c3a0a5c38a8dd91a1e15ac3698e2b214a387c3b990750cc62cb41ff8e2682ab02740888e1d052e1c546ec8ccb11aa05542228e331b6215940ba8e1f01220ad4068806f1c2a088c0eb829f80ca1a8485d88531606198c87580052222053c11042238376088c71241758222387438a8dd9013a0a5c2228ccb1b62159446a8e3302aa00440ba8e2505760a7c1118e150eda023c70b81b90551088e0de8222853f044470e81d90112111438a8dd9013a0a5c665806500221a8485d8b030cc643ac25391110442053c14f4175822238740ec8089088a1c546ec809d052e332c032801102ea42ec58190eb094e0884181829f82b638520bac4450e2a376404e81111c3a0a5c00881bb1c2a05d411086b920ea198c592800702b6129c50c417583763854180887a8223044415c8e33013a21f42da8e30822301c40ba8e2d211e38ac71481751c5a01c40888e2f08b2034400d8d0e822305d471680711a1e027438a8dd90036034422d8e330ace0a6c36981111c4505d643e8e310b7e0272088ce13037a385204ece2102ea0c7c04e856b1c51) (ReplayFast.packedGroup 6 0x256a28fc11d2475064626284c1060a0d4c1ab81ab0c6e147c52989a3151205c4547884f0e8e14ac2328a67097a29d423c8191012a310454b484f94a6268c54481710db63ffc25e8a748a3f0d4c26081ab060a2a2454784ff153906ae25e884f0356147c47c835d0da219e418289132042240a489c1ab109e0d5c69b89d0920734dc1ae86cd0de247dc5d748f9869e213c0d584bd1a6e2d5a47ac3cb10e9147e2608b39109e06ac1a788f50a3e3fec54f451f86ae06ac427834f11ea26c4253830111f22c1c2fa91270c361d843b486a50d2a19fc499816902c6063c0ca852f01ba00f428f8d9691f30d3c47a80e1160923d642781ab11ea170e1c590ff0de2170c72148f58b7649bc30e484f86a621c2186c3b909b106ae25e88f9060a0d5c1a981ab061a19be15a899883570d4c47c84bd03560d3c52c88af14ed0c361a98357098223e425e830d060a06ac1a78903122e23d4427866e920723e41a98357098212f418681ab069e047c4ca884f13490c36536830d123523e625e83570ec522ee34d88878a5e16f41c5484f89fe2bf20d5c4bd06a60d5c0d5481f811a0a2a3fec387110e1c8a383c1f31fe51bd60fc820700690ad615a8953024e2462379c3870de21bcc36686bb186519be5458ff11249195680f87da8a7f14fc4e9811f023a29d229fc95b1206049c491451f8cde026a28ac35b068d113e73992551d650c16262844f09f60d5c25e8353069e23e4182881f0b0614fc28a8b4b0dea2c3a28ac5830a7e44ec45d430591f2113c28a84fb06ae0c1430884bd091218dc9168353069e147c90587fd11761c1c5ce861b0ec21da4366867f0caa2bfc49f924314ad1ff631587fd198e37141748d5e8cab19542948b128cab213c57e86548a3f23e425e835706a6147a47cc357097a0d4c4368a70917726cc4de89971392271c16c85f315fa219458781271365213e5238afd14d1207e4e387079702299c0938b308deb22bc32ac9c922762e0a29fca57148e29a429f8a668a3f35f45cb8b7b1a6e298a227c30509120d5c31b818316123182182c4bd06ae0d4c1a783050caa147c37a835b06be26bc3cd81271a6e131422746f5869e0d4c1ab84bd060a147c16c8655091218dc1c386f10dea1b3436e867f05e23b740b5922309c213ec2948707024e27945ac89aa8e0f2ecc5ac8ac88a3f19541a7835306ae12f4182837b0a3e290c1af8707132228fc09f891512251c1e4c88a3f098604fc1a087071225147e32a834f06a60d5c25e830506b6339c32a834f06a60d5c25e830506f6207c53b8a9d098604fc28f81cd2145207e32a834f06a60d5c25e830506b60dec09f884f0986248c4d1881f14e9213e1a98357097a04fc32a834f060a0d6c1bd81cd109e246c536830d1ccd213e1a98357097a04fc32a834f060a0dec31b884f214622ec47c84c5124523e608f84c514e922ee85185ff06b623d48fb863f1d5a22ec37a8f130cfe16dc2974655869e0d4c1ab84bd060a0dec32a8a5f147a265452c836d11f22974261813f122e24560e6893491f30d4c1a78655147a297c1ab84bd060a17fc1b68637204a186c27d876103061b7474a481f86821c1e08f8e868cab0d3c1a98357097a0c1424486370e0e0d3c32a84c5156d19561a7835306ae12f4182865511f2130c5bb91ef103d23e61a98357069e073426288f88cab0d4c1ab84bd069e0c1428a84fb06ae0d3c5ba82d906da3ff43bd867f0eee1b3417886550a52250247cc37b06822ddc8f78f16903f0d3c25e835706a6207c55b82d90c6e060c0b58ff7068d1c1e38389a722762aba383c5f90c3640343b0875f0e0e1b747d1836d21fa29947fe43058c6e213c1828b0d153e17fc52289b105ae24cc91a84c516150c161bd830511f229544c98a4914760d8c09f81cd122a24d608f8e6691f304fc47c8cd3039a3992182c37b09860d041828a3b15422aac47c8d36860b0c1452a910914a50c1609f82d711f2395c743830506c6282c5a448f9926a26d409288f8926b049c08e893496b318242044959967a2db44ac8c0e96a717cc91a4b3194ce2c5c5a987d317412bf61af9024909f12d45848182909b21344274a7193d221c4606913b176d29960b58c4c943317642e885df0bca47aa0f6c5e30bb2177c2f281ed197a403c2bc4a0b90ca2952504c36d223527fe1b68ffc93df17e42f98ada939f2f145fa4371841a0dc2076c2a301d927162288c56938717f48a749bf8b22398a4ddc52323252686222875282270d4c08943d989ea0f624cfd24924b9266e06d8f14930f00e4809493d8c1a4742446c457111923be30a88ee89bf13a426f49378b2624da493c5d30bb6247e2be85a092130d548ff490785d2481247fc5fd1fc523ce2f78d7491df17cc5ed45a38b46099a470c0e317092376071907880b7016c8034153836a054a1ccc38d073218e2375c2a50dd523562eb90ac91870f8421b48bb82c23c5c12b8dec915f47dc4439008912317d430d488f86b621e2445c3eb07ba3f542f08553232e30e489148818b5e457a43ec35105a207041da487b829e0db416d87f090f30b6c69f48778b363ea2438c87114c921d62ca908a90e32a544fe886d8412217e2ca865090b308cc889483587961ff2398c4b102ce1a243984833823e40a2407c88723ed1e961a782cb22651e86093818e8ee3166c6094757810a)) (q (ReplayFast.packedGroup 6 0x1e1c453889b0bea1b147538de11d5e394c2b5879707e604647598ab104a63a92362c8831f421da434a836f114617d43c38025003204f406081c9004601c4036814f029220e419788150e66449c4a08ddb1cbe39ac1f98ab08cbf137406081c9004a006409e85a7118e132c1b7802300e201bc08f8e531cbe39ac32f88df0ad639cc12c840b1b35197e08f8883004634dc4d8883310760cbc40d45a780461494280c335067a133226ec0c103920dbc011888300e201bc03684c9098e0404463832f09ba21043dc88b311be17e40a78ea71bc23abc87f926b0a02222226ec4c911ca17d426e4547829e145668487d089bb220c263927288131794252436f80e216442bd80cd0196169a1b0c2d722850d6e2c288ce839f0d5c63840b1816201da094c20504bd008e01181290f4e131c01181290f4e12f406081d1118e008c09487a713461ef444187ab066a3e84176876106b61b743cc81cf09ee04dc1aa81ad02d614543ce41cf9346008c3de88c70f563e843b4867f0bee073c29441298046268c3de8023110601c4037812906c20d64190879906c61efa1b0c8c7098230bc3d5435b80de01c4190835924a62354026879511e61eac88a87be82530d6c929806f00e2235429281290926008c4d1804d0f2a23cc26641cf8046220c038806f00da073c7558f1b1e0e37ac3c490fe86b70d6c292888300460304038806f00da1dfc0e887991d563c6c7838deb0bf23e7c18191650ed611440de869b199a0e221adc4a70a4a124c4d184cc8253008c4d1888306b604a417684ab0f7a0cd41b784fb06c217cc3df43618c361d7c7d183610f7d0dbe03786c5097241243cc8489224a1ebc0f9902707960dba094c12900e201bc26087bd0f5617dc7d084770ed61a6c20484fb0a8e1e5c26e92571d7113763bf806f0cbe114476484dd070d1e5e06d90fe8cbf01dc3338cf5070d151e037806d1bca12b470344099f421dac34d875f0e5617dc257838700e2137492b85351e0d0d86038806f204a10241ac836089bb01c4037835906060d86190879886b7008c4d18d370f79008e4d1888300de01b4012801900460d6c2498141244220f429a84c106c220a445b81251cae3a2c2568e8e86c313041b0915900de01c42a3436180de00640128493028213047cf87610d9a472c40d814f1cae342471f435b8046220c038806f00da009400c835b0cbe20540a08787244220f484684c10446226c7d087610ed61b3434d838706b20c8441c8ff5029e0d840908ec91bca3ae422284dc8cbf008c0804547901a206c1908fa106b230a21adc0231346229c080c4bd098e0cd2011c883019601c44d980231e0e3c6c32f810111520d6c41c837f13490d6e038806f0642491c1ac89af1145040601181011e3e197c78d80711e0e220c065835b1e2e40941bf924711c615bc3a88f2286b701c4037835906420d6c57e8363106104064418025136600640118f93027a268c27d8101099a1e5c2a391e520763c5c45c835b90960d6c43948b98cbe008c0808025136600647c9813d1346133427d879723ca256c30d87610a12045c2a3903b1e2e405c9344797804626cc4d18101099a3e4c7c785ef009a14e2080c4fb02021b16038806f11aa3182080c06d004601bc26088c71bd6197c7c98117187e14bc06e8eab037a129c78d845100e23c1c065837f1e2e0a8c1818cf70f0a187487487610a12040214fc297053d197e4d1865f041a235a32fc9b300463e4c7c789a31106032c462884706f221bc1ad8f168047268c06081d10cbe008c26088b68047268c4d9865f114e008c08b888300e201bc360814f108e0c841ac8d3d20011b060b191cd0d25197e360865f0602220c065837f137a053c45c88af10ad1b0606086c48cbf03040e884c10046045c4d9888300e201bc4da895b107620e432f861a804703040e481d11346220c0658cc109820de43608023106222bc42540239106268c06583790d8201b44de8023029e0d8c3cb49bd80de3424762836310e51b0603788b710de211c478835f0d8126ce06089b3098e07424d9c9a3110603340378f1b097a131c75589b3116e12b42908f1e936701bc4638eab1e3601c478389b1136626d61908dc706b217c461649b392b6186c3b4867f107612b429449b18606339a32fc65f202d26be2b78fa6935704dc1aa91970bca0bea4d3c5f921ad26961b18f16932713144c949a39346165c7cc49a381960304038806f06fe132c26288c7066235040e88f071e2e0c0c755499786b201c40378f9a932b131419e899389960cd24adc5f70bf220ea4a0d0ff01b605a249fc3eb09ea415249ac031004a0f0c39a9140926732f4144408f811e03423b8ca790ee22a0a0d4c4ed205a06a2492c085011638da491c171239d246e2fb89ee92333e742524917837a2262011c0231c0524561a98d268eaf05843ab448f891e0452489c9a116ce2af2481c09121951bf604386fc91f31044748484f807a1c623d0c0d520d51dc6548850514f51d768b38bfc8d4f17b43ae45798ee23062295c753007e499a1e1c32f19810c161e190c8835717642f18578832306ac262835713e206440d584c5060a2fc20c8c19102e213140d58b17098a06ac4368b3e83230644295812703560c1426287a10d4e3fa439287db24822cd2295c1ab060a13140c884bd175a2c7c28f81ab098a) (ReplayFast.packedGroup 6 0x8c026807100da06f425688b3113617d430d87610a1205ec0b081251bd230ac40d83a7202905ee3ed850f0e7a42dc3a983f508f612620bbc52500e201b47a58dfb1e16058473e819d1c92059e01c87188237133c0bd40fd80e203f408d8445088e3d3429a8f0a823701c47a584511e1a14d47a740fd80e242342988f0b08a23c3a05dc14b01fa17d430d87690d2a01c4037806d0176378c75d80c11d4e058c0e8908d007614940c78ebc81fb01c4037806d0176378c75d836f0182018c46d81c31d4e1d843b481d1211a14d428486950982131c75e8ebf02c622cc45180dd088a12a401d811b166e333c1dc8494817705dc05a80bb02ce0dbc07e88830296070c3b4869502c600ec03c866320ea089c684886683870dbc0a580c100de009400c8fa11f3e22cc42084bd0982496445181d10282209c0928e5282ef059c07e814b00460304037817703a23abc4448ea904963a940ea81c31f423e7c3a541c39972220a0bbc0fd02ce0dbc441814b0982131c45988a31f4217dc3af872b1a72222487f416781fa052c1b780c100de01b40b38de10d1207443b584c11f4222ca07ec14b0bea186c3b48695018201bc0b18167007603f475781d1211a14d4292822481fb052c2fa861b0ed21a540b1816700760304037856f0ad605dc0e8908d0a4a03f40c78eda81fb0304011814b0bea186c3b4869502ce058c01d856f0ada05dc0e88535211a1d7c3b0811900de018c20281c31db23b4c22883b904b23b0c14b8b2501b6198c83486fd0ea63a8c254819903ba1d6c71a80fd010a18a20e1c0c1029617d430d87690d2a059c0b1803b0ade05dc0e88525031f111438c417786de0334065806f02ed052e08c836f00460304038806f0386087c3de814b098e12f408084f7026e231c0e888b706aa0cbc8c6884702d6053c3568ea71d5e23042b58483249e3aca0a5c02306de070c10f87bd01960304038806d0296229c0928829065e211c10e81d1031e05846f4830306f237b20c7c07100de3a9c757856b031e3aca10ec02306de070c10f87bd0296229c091811b024a20a419788470c061e2c038806f00da018c26088b708ee053c10e8ebb1d4e378c1f9908d1d7a0374667854d05ba233210ec02306de070c10f87bd114e052c0928829065e211c26088b7029e11dc29281230c0601bc10e8eaf0e62423429a82259daa3b5c2238718843b008c1b781c3043e1ef4453814b024a20a41978847043a053c23b81230236180c3c5806f00c60fcc2b6856b002e19941128905164a0a7c759908d1db50a7e12c840b1d850896197884702ce1a4c34e886e843f265401141c3932a237a0a5c14b118e130426587bd114e22dc0e18847029e1b020e1c14b118e087c29a8023211a130426588b7114e1ef41b78071004a0064197814110520894349816302d205340a481c31cfa12b473f41c38f160334065829f1d2e3a6406e8447031e3a6c0e185a91d390a7e1f9856b1d3e12b412c8e8501b62ac41298e76844b14246de421f8296231c26588a7098222dc23b878b0f7a008c03880250032087c423832f02820a7a10fc601004601c4037806d00c600940a78ea71bc23abc7298163043a0fcc2b6856b0aea1a4c7598ea50eb60964205803d05be266c667414b9106149410f84c5029614bc3a7869b11e247dc437421f8a02008a0a5c0c10a4a0744011807100da009400c84a702963c2c72f8de90aea050477c82ed03eb00f448284d90cca005432581f48297030429281d1004601b40128019029637c4735857502823bfc176803d120a19943258726829713143c580c10a4a0744011806d004a0064222856f0ad608942ba8141065e211c10f814b09ba3c0c6fb803d16551376262818e8297131442387bd018207441b780cd019601bc0a581778b4a3ad208cc36f018201c401280190392046426284bd027a13740bb88df0f7a229c08f829f9cbe39ac2b582259ce6063e2ca88d682ef046426088c709ba220c25e836f02ee063c2fa9270831f1ee408f88a282ef046426088c709ba220c0128019097a04f425380c1039201c4037806d1ca6376c72f8e6b053e30fc294852f08a203740bb88890cb22cdc87f85f9044905de2fa856b0c3636243b081770d4a063a14fc0c1039204644418025003212f409e8e6b00e2397c0378e53053e0dbc01188a30ad60cbc6c4830310710a7e08c84c11106137425e84c506de008c038806f0e660d04255829f11461e9c40a85f5246a3ef4379429f8182072408c84c1118e220c26e8025003212f409e87331cd601c472f806d1bb601bc729836f227630fc41387830a5214bc2fa81bd08a2037414f90fe89bb046425e84c50fb21f8c26e87c90e6634da26ec119098a1f8c25e80230982231c1b787df0bea1e348b2861b0ed219fc29784470ebe1e040128019027a129c06081c900e2018c19787cf09ba052c28a816101ba397c735821f160514563e78fa301820724441807100da37c46f4856f21f21f9226ec023065e1f3c28a88828233008c08c84dd132a1f8a26ec1190f1a1f7426e80231106169c399832f0a8e1f3a2d3c1190fba3e843b0850909ba405c3ec411989ba008c2d388c7099604643de87ab0f4e3e843b08509202e1ccc1978799110644243df411989ba03040e48025003204f42d388c70996220c1b7802300e201bc036865f1146))) (q (q (ReplayFast.packedGroup 6 0x53408081c30c361d842848733092e405c2e287ab24c6206a0e1c14908da001c0a681f3009a0d4429c85eb106e449441241838202001c1998465118e14bc3a387490a121aec30d85c10bf220343cc915b107105ee2058148829b0524205817a829305340bd8149029a16545ca8007009a13c48ef417f8be2371c0ba4149829a0524202817b800e01c4036833904cd05260a48007029a0d3406080190672008c1b889ab039602a41da862f087e224a0a4c14d000e13340a4833900461fea0a4c8e500da104c2c1814d24b205d4463814908f23f5c00384fb067203b492c80070196009400c8c55027a05ec276818307022b84028417b804620020bac5f90bea16444204149918e49642c18007069a05240ba876109f61424076917082eb1cbc0a4c6170e4605220a6c8e5000e01b40a68175066620342fc861b0ec21d7c3b485090e5619fc0808795102a05ec46384ab099a05fc1e58819082505fe037849508ea12e427d852882f7001c32385f90202130440a881b08ee20240a787c923b612ba0bac07100da2064133414d91ca0534003807100de01b40ba83332226099c1ac85830b2a164446c8877119d05d60ba807100da49b41318209107d05d600381750666210a0bac07100da0064013826704be165410c416782ce22820a6c8e5029a040445085f90c361d8436682d702cf47243db414d91ca01c403685950c41052e1ac800c8177494c05d41498bf2212a094c64706a24312091c125201904863de87bf21e21ee208dc40905f9046609b817f0bca465a07ecfc30cd103b6037903e8177001c026807100de0cb446a88f280c7131c3994023800e01c403682cb0251005e2748c66800f1eec011836f0296001c26081670ed21a543b086cd098e02ec08d814f023220e41978815002e04840b4803d05e9005e07e888300460dbc0a580070982059c3b5869b098e046405d811b029e20e41978815070e1d8436681db01da41d433186b521521ac41c582970f0e228c0a4814d0bee1d9c33b806d00c62c9400b847f07e6152c6f8875b211a0b6470883750b7e15c208cc0bb023605240a7814b0bee008c1b780070982059c3b085090ebe046427980fd009a01b40318477202e0584091817b0bde0d540ba81c303ba03b435881f5002e0fcc6f883a70c7107d6197878483870dbc00384c11106052c614816682f7052c1b780070982059c3b085090236405c092814b11062044457882a82370dbc0a580070982059c3b086cd098e226c08d881b024a0d7442b4177a0ea198c592417591660cbc6e641678c363e842fa88b2800f03f405d814b06de030446381d1000e11940b384bd02ea045c2978749187e1aec44888a282eb070c29787490d761874804856b11c5059e00380c103a202ec0a5861502320334266833502f605d408d81c3090605da003c8c70182074405d814b0c2a0464003833502f6046c7d087690cfe070c25681670a59070e0368c651be1059e0a58883000e0cd408c861502f6046c7d0876b0d3602ec0a68355099a13dc8c680c103a203f4066806d088a12b43a2851b09b60e2c2528fdb080a427492a8e72823703f405d814b0046220c19789b11075001e0b380c103a203f405d836f019601b425e80071be237bc2028df70ad6228c6568125104e4964420830306fa37b2003c4a702ce03040e880bb0232062c066816103ea070c355864b20d205b43328987000e39bc7938f251c8a1ed40cd8f2b1dc6367c0da80ff0235001e25e84a7004600944828007007a087473585751dfd087622283f483eb02ec0b084bd094e220c06081d101fa052c0368063004a006417681410de6170c69b8e6b1cde06ec1518fdb0f0e111458141c38176058425e84a70182074407e8023004a070c0fa8015000a075426c8e6f0aea3c020fac0fd018207440b384bd017605840e18023004a07d410f85751cde39a42228405043a15ac739421f9e02111410e8efd0ad61014781421d897a129c0a5836f0e96269c45141f58e4e03f20e1c023004a39ac2ba87271dfd059e44180c103a203f405d814b0c2a0464011806d004a0f2c20985830c3a1dac34d81671be23c9c0b0809d1cd6198c0bd9075097a15d477f81d501da0e1a0b3c883029601b41e584130b0618743b5869b0ed219fc34a88c70182074407e80bb0c2a04640b38df302d2045c07c81c313421c247e185291ba21d020e1c0cd00da129c25684cd1bea36e48cb416787720f2c06081d10176052c30a8119019a058401f8167099a05ec8cb8e6f090613640bbc51b095a1d120b3c03f0772052c03683cb0826160c30e87690cfe231c25384d90a5d03f605d814b0c2a0464060807100da03f40e88f0b1bd2058472f81671e1a05dc784803f07721364253817b899a04dc19a417781820744038806d1bd23c2c0a58615004600942518be5099a15d417684a703ea3be20b3c0c103a201c478588c7029611941ff8f0902ce198c83481770bea31120bbd0a7138a49aa0b3c0c103a201c41ff8f0900da37a408c80cd0196261c5968e3b1e0a11cc44691d305a503f603880fd211a14c4785817b1e1d03f605d80fd023213cc263804d00e205dc0bd81c302c2059c72f8f0f19a23e3c299863882cf149403885351e9e39fc0ce81671c95070e038806d1bd214d46fe417b817603f408c84f3098e1304292814b06de) (ReplayFast.packedGroup 6 0x70a003c00712310ac60038902811f001c047405b800e016a14fc0070de90a3e003888a84ef001c33a4227800e122a112c007076d087e003865a843b001c15841f5800e4222001c0070005077600383c080d3001c0344037800e00da0edc007186d032600380c88387001c37441b3800e0b1a0d4c007247905fe003923282eb001c4844167800e48520aac00723f9053600391f88297001c8fa4149800e47ea0a3c00708dd04b600391d48243001c6af4101800e33aa076c0070d6503460038bc2819b001c2cf40cb800e1cd2060c0070e9902ee00380d0816b001c2354035800e00d2038c0071f3901be34b8dbc80db02941474063a37e1d242fb8c1a809b047419d40298626057a013c0a7051d009625689128047001c099812c803327dc0ad4007800e006419f80250032264c00c84c500461ffa012c0191326009400c88c70662140c00c893711b10096265801980320404003802500de050419c8063004e0784038402780c6009c00c8101005201b41f884f900de40cc0a48007009a0e62038c00700320404012806f02820ce403688a111ae045c01383cb099a126c05d867b1a2220fa036c00700320404012806f02820ce4038806d041a1654132406f800e018c1a88149059603040128019016a01bc05681a9036501be065806f000e018c0a4804d09f20e72065c0b5000e05241658f930f2102d6003814900de009c16580b507c2286a05ac00700c605240138101009a00a400c83f109f227ca037c5eb11a1009e003806302920134038802704b20e8c199824b016a465427c855f107e0e7403780cb06063342065c0070292009c1d1839104b202d48ca806309f2013466f839c80df01bc64a40b580da05240138259082600640808025000e0ce40a080630596030423680ad1629009e0a480070596032c038806f00da009c09080ed02aa093c0668ec91d7237947678ec7077215ac01f82771d821dcc35c907520e2198c1fb80b500f103360368149024203b40ed8155049e001c1b880cd019601c40a38e0d1c0a381c6fc856b0772052c41f86eb248e1aba0a5c06d00e237e47038149000e0b2c0658027029e0fe4385904b0ee609dc7004147829204840ed80070bde018c026807102c2051c783814d1cf1051e0ed800702420dc40a480ed02aa093c0a5883f028e053c16580cb00e201bc013830302ce3e6c7388f691ed60ee401f83f904ee1c1462d8f5482cf052409080ed02aa093c00382cb0196009c1cb8f191e363c8401f83b90ad60fe43828c5b04ee3c420a5c149049e001c038806f2226491c1cb88e502963c820aac00700c60d440a482cb0706032c038806f004e0bfc79682771e5e3bec1cb81971e621a1c0b78ee481db0484003806306a207cc17f814902ce0e5c7e8810102aa133407684fb094e231c038806d04ca102c0ed8117115605d40ee8e7103860c0c6fc8f4302fe3cf20eec07100da07cc13285830292001c165831b100d070e7018f691eda05fe01f830c82eb211c0bf916482cf01c478c81671e0e05ec78d416780e201b40f982650b223c8c0a480cd0a890556090800700c6013427991de829b0e5c1d481a08243052400382cb0f2204842ca81490b06006408080250282001c165807100de3e4c1cb8321100e05d430b87610d9a20fc412810105ae059a090c019020200940a080630292001c165807100da009c13281f3043204847c983a9038a171a090c7bd0f2a4494090410180c605340aa89ab0201055600383390201053603184f70bda001c0a4804d073a0f7c0808149000e0b2c00c80c1015a018c27b835100e204dc00582ff18aa06cc12790b1072e20dc44b8149049e01c4037814b1f3504863cc92530241018e003814905961e44003814d0672018c012801902aa12f409e415581823e4c26081ca829b018c0a480070596201c3f487910f86047425e8d370ff5018e0a48007059601c403780250032053419a813b0386018c0ed8f93072e0c844ad87ef02aa1ffa0edc149000e0b2c3c84121800e01c4037911306b20484307858120da16642c1909480c7070c0a68335000e0ccc4ad81db0f321e5416b806310c9076e0e180070666256c0a68335108605543ee9265103505560ed87c902aa131c3ec41db9f421d8428492651012040440a41c38292001c1658806829b001c0a6840311ae05240038339069a053417f824f00e2315485884030016052c0e183971ee2265c41f41c39f261eda0a6c0070672052406680cb029a22ac923824f0b5223940a58f8d029a001c038806f22260ce40a488ab049e0e5c923814b003203040a48007059602a403681db1e3639440e18e0c83b701c478341c3854a1e820a6c00702920b2c0a6880683070ee41e6414d92b6186c3b486950cfe210c0038149059605343c8417b87721b9a0a6c025003204f42638025003204f408b8007067203040a482cb015201bc46381cb1e36128c78c83b91d5638f40b4852f029e00e426c414b841a0d6a0a4c17b00e201b413380070666052c423817b00da01c413181f30f7a0534414814908ca01bc08088a7024a0bcc368867b0cfe1f6c4608183118e12ac19a8489235e149a0c1c4c11b7a22da0a5c007066605ec036807104c605340a481010306191c2a084c112b6186c3af86d50386205444d87a710720b5c9328d3f02961f620e1c4c112b6)) (q (ReplayFast.packedGroup 6 0x18743b5869b12b101b621d820506a617bc03640cb876a0c5c48d820506a6084409c90b105fa046c07082e30c2a133430b846d0ed61a6c0658273057e2562065c0cb04ea07d2065c27d0c3e032c3c941ed80ba0fc2036c915192e07b4036802700421d520fad00f0af501b61a985ef03da01b40aa4139840a32f411f827282370ed41c083b505c6185410884c70c920d4c1028d6708760f7c27a811b027207d40c385d30bbe0dcc64b840d0739084610883b589c628b21d3d21904c10e762c8928108250c6e10482cb04d10b960e284f3162a041479442e38b06161417182e500322bba172c2e5063617e430d87690b722fe433f852e8637131c18d82e5072325e454a8343176d0cbe2aa83d3091a433a18dc32f05ca17e42c1831b07222db2197d09f05cb16142c182e385c643cc7f9820914350b8e1978b9a842f081451642039ff6449408b81f3232e17842ad4119826e04648cb8217040504862f182e305ca04848db4287850e32d21c8ca2d07030ce41a685ef040a0b2c64b81ed05110df630d90ff0ec20afc352914505210dd68798a2c86df17dc2fc8ad2842303845ca414b89ee04dc10883e707aa08140a5436787be10fa1aad11703c9082e9138507051107ee00f81f9249504ce2fa8366804704cc10581fb004504ce1aa8a0d05fe04cc0aa402386aa008c0aa82fa82eb05d42ae85e321650d9e2fb85f915a9016e1f5805a86cb049c8a84203840601c21adc2dd17290d1e5f584fd17a90d0e2fc82d71a8d0c46134831104c5016e27b8583127e157c097805a85db194450d401985da16145cd858500320cbe4368a3285db16ac00c42e1859604a216ac5510aa603d2167c0c3019e11ca113c0f5044d016e2c183dd0bd6006c7ea85e10bb6175402d42c187b63f5215dc4fd1801041e7f38106815b007405641e58eba2f820eed0df064106be0d780ad1e5106ae1ff84a480c30f9c030416598d21dda098c3cb1fa504b66c78412814b10ac1f180a5223903d609c80f480b7016c252412389060dd200cc0190982077207ac1310069032e8c1857a8033161400c8c0b0b0a006406589e703ba16145e7897720121d84284880903c9006630781dd00360aec00c8bd504660ccc8da85f3164e04b44b08a7d0246131c5d240198576032c0ee83330466183c00d8583236a04b400c80f5035605945428a4f02e20b820b2c2c106b20b3c0b28b2e859f17dc16c9235124625a2160c333046617dc30788590646051416a923512d224e4282817109a906ae2fb8a9912fa48dc5a040f58c1e27b44ed850505a219842cc81aa8033006c199860f046646d409685f7098e35f416082cf00320d6407a891d14de202439085ad0f8d03d669b85491639006631283330466183c42c832301ea174400c42cf939a267447e812313710b0654c8bbb12fa048c5a042bb8582077406582bb098e29f41678ba485c316b438b42d18a0a11f4191832706b2051432042cf89260bb46be8d36858308cc30780cb03ba0aec16084c714de2d544aa8d7d17763e848bd83430ed20b541ac8695065605140b142c1892635f481442bb865e0aec1ad41e5898e2ed2065c0cb03ba161460581e506a2191c0e28333076a0b2c51541e58b0a2dac1708b3a8197077400d82cf019505962829024819707740658165098e2d520b2c1dd0196059426382e1163905960ee80cb17762e641ef846d085228c2065c1dd0036079416780cb02ca296c8618b5c82cb032c119860f05a20b84804876b0d361da434a875f0e561d8428485f310c6293c593812519da11dc1a182c1224e126416a835906ca0d9c025832b028a12bc0b2850b10a50b861af834285a3456454c41e583ba006c0f282cf8666078409482ad05a202d467880c1063d07964a1897d06860d7c49c41dd83ba2fe20c0c181091d032e307835505c2006c2c183c3126a0cbc8a0823301960c9c49e815a83bb0b3c0ee83550b0a006c1e183172282032c8da8a2a83bb16140ee8b3b1526302c4bb85f302462ed425e8335179d07761b78333068e160c119893d0c1e006c4df9147063e176c2f1855701ea470c8c0845b21c6079403f826503ba104a1a3c36f059e08cc199858306fa25845ea8a7d164e17cc8068691068e048c08b81f317822e941328483080e465a1bec37d066a2a621bec2330c1e0ccc2c1837d1682140c33090250b320d64346437d8bee46d4119860f00360ccc2c1861b0ec21b3488c81f31fda0994165807f02920c8c1ac911514610dd62f6862522c61c7a1b8c12f000d0dbe1678c0f0be60d1c1b78b0514b6250c5b18123201a2d5408b8483232e0f7c5a6436f8be60c6a1adc60f0b0649fa1a3c5f309fe19842d98fd886873e9c80485b524490b3e4f4909f059e0c5c51642cf86862cf42dd8a9512f20b3c5b64343866608cc307801b236a04b459e8a9512f20b645a98c0e85770df415d831e825b0b84005812d02060c9a19dc907241d0cd62dc85ad1f6904b609688aa838f071c340432d86da48c427f81710c750b6e0a782db06da0cb469f4331829e1fc2196c6d710fe1b7427d834702d61de218dc5bb21fd0c4e08a8343006908461a984a50236121c242821103fe00d2181c0dd168900967be8e511f123e1476780251ee90bd606281c885e740b40d842dfa05a3ca216ed15d039d009e1ab8026858f39b48c641c385a2) (q (ReplayFast.packedGroup 6 0x6ba105c1c509e60b9416f41ff859602ba0f1cfc701a1027e04f90f4828f051c21f411383c6294202bc057050d03d6089835305f207fc07a417582ea2b643008af682eb180c3028bd881cf05d407341118206483a011c11100460c5c1c0411184160444606420b8416083216ac3e51f2108365ca8111126e2e7a100c405002d04861f3801682230484088831700d904461768a2c8153447402a8111015210dc06290f683eb1614576413987be31d2011c12100da008c19e8139041a16543288b9e82730484011833d00da3032084ccbd03e9032e20381868047008c49b80ca80470484011835305fd032e01183531459008e01189370196325c51640cb819604e401185df0211008e01185a1024201b40bec37b0785008e0908023192e04e4506859102fa032c100806d105e0dec2f782d5081a0ed216ac4f307561c3c78b417d846e15ec57d87748047032c1008139024205f4011806d11d105f62c8817d21620ae48c182d50242032c100806d07a62e7a100c64304010c0e067837e819704e409080cb0046463c27c8302842f368c67f40cb842e04e401980cb041628b2102d0ed177d032e10280ca85ab179416a4217842e04840368b9e860710ec3fc4217926e2e520e7c03d060506463cd8b0106be0d8c550418784d2073c13241398272132c10b8c970242177c1bd818703223c5a0c3c5430a76061a0c8c1390996085c090819110990ed67af8f710b7e3db2140c3b51821085e09082fe8273085c17c8281027204842f191b9109a0dec0e68f16850304842648281040a0bfe0368a34850317bc17c85df05fe128426484c702420a021e1c82f0af23dca1e0c5791f150ed62c28c0a816f178c2ec80b68763165c7e0434d880e10141334347a41a138219cc98112c6327c4ab41e583ca445c1a341218242085e106821682430ec419c834d02420ed44998260876f2f141fe89cf09fa2f7a1dac4110769048619c87f51a86048451643b586721fd44558d4302420d341d8826904be1644283924c87630ce43fa8d43024244b214ec2a5053a3d721d6d057242503d60aa80f4872313d421e438b871615a42b58f7e87173cfc2b38f48870b14f43804381926e28b21bec0c303950d6e01d803900010d0e13382b707590bee14c8756838f191c0e342d58bc60f2207ac0f505f50aae40486cf18b909ce3538a1a846b127c2f3413982720bfa100c607067a45da073c92b06120fac27a921d223a015c003820101520314073918b1fb9089e1ef8016842b43e42d891dc842724ac1f58201042a001a101c0dd00ed076e23e914c8323084c6a883531b960be41eb83e902a905d61f58016829735f47324131826a04bc0ed4119812e10446c2406d85c6185408c806d156a24bc30e876b0d36052c4d6838b140e0afc0c8813104060d0455a8a0701c22bd42fa82090322089c0ba8acc8407038410482890a0e1654130414b80da080c577814b140d080e0368203140d089e1028226840718541a0820302632bbc036c13104e604c417185f90c2e1dac34d875f1f461d8436e8119032208d40368205070a0aaa113c595044d08d608c823505c617e430b87610d9a21c47fa84bd0ec508d6098823504e70b8c1d88a0e846b08d40a5827285572d0c8208b4684e708d4036813105c617e430b875f1f46301c8208c0e846b18541a0820305c617e430b87610d9a04c4438876b0d360d6a098ca15128a0b8c2fc86170ec21b3409889c11a9221c42848b6d046a2d5c08f88f5093508d610282d516a104c650a813102962db2098c119128a0b8c2fc86170ec21b344388b6d1fea0d0c5a8811709022d5a08cc119046a2b5c7d087610a1209cc5038131159909ce5778235855608d413982ed8416286a155c23505c601b409986170ebe3e8c1558bd716be41045ee42ab823208d403682e30266185c3af8fa304e60aac3b08509026304c443a42ab96ae2ef48208bbe84e72f444bc823500da0b8c099861716da1d7c36a888f167908d608c8871046a21c415582e30bf2185c3b086cd1b2607cc139859505d90aae4388119046a0b8c13980e10266185c3b086cd10e218541a081191fea080c3b1427382320e445774235959a4564497420b8b2a083432842038b2a0384104835710ea482c8d9820b039f0aac11a4175823e0df20a5c20d0b2a35440ba41198232052c1f28875140d052e577811984e6052c2ca83e5023221d410189fc82972db451684c704e6073c09982e30c2e1dac34d87610d9a0d5c4dd814b10e20d6e6c981f306b5052e1ab814a84e70b8c13985950c2a131c0e683e510ea3c841c083408233083408c42d598a60c2416a4381841a201450d8c5305ab0b5449542279aa20f74905855f07de089a139c2e316da0ec459e41218b2a048208dc62b04e5046608d852302310dce07888be8583154416042fd810e249216ec48507b109de24f8276851f01946674275807e12da139c6310ded0846184828e839f073c8bc8aee839f01b443882e30c3a1dac34d81cf042244945ca8a2d03e60b745b642118b161c1c89241cf80da073c30a8341027e0b8c2c888691d21073e036861506820b8c2c884c7039a3c820a6c11d12f104e602e87548237148c0a6406d8b2201b2065c027039e0b1413e406d876a0e0408d83b5040a0384171821100da04e4065860d233a15ec8078273057e) (ReplayFast.packedGroup 6 0xa5c06f82c30d8e43ac82685bf1cea095474840a581420ccc0488051004a191c1c181e11846029440983211cda03448c3802f02b5029603f86470666308c190815b005e0864208826081430ccc0488051004a0ec4050835906ee02d40528397071a05bc1d584f319e20f8c27d922112f60064207897c82df00940288091014202940e18441072e0b2c1bb80b5066614941d881430032204c6ee8e8d1d22093c4278e74828714fc73240a5804a014404880a106ee02d41998525025235f46ee8e8d069a3a24745803f031d02861998647070607841908c231cda0284052881301a30c0473c8e871cba05bc74040a58c8e0ccc6119187005e0b9c19440a18c8e0ccc611843b064102460288025066608cc048813f220e0eac0e281e109220c6418e820b23763f9c66d85e6812308c419980910482092409480b51afa3a0c0528e8c812308c404880b506660ec406880190142090c1cb8f20814314940948d7d1d2237740508e8c81a334ec0688397244225ea068c0b50a4a04a429f8e8d0a7e3a0c6ee80a1014b16fc74840a1847a39d4745803d031d02463238333184628b2028c4c7004b0ec401284cc806313b41a340258062020403f83b1066600948da8233029202840c080d0804b17b4018808107620ccc0d580d1004a090486f8399064100961998031076202040d580d100a204bc012841104c2077486f925106ee02ec1c18a2d03f20a7c20692110b42029422e8423205a051c00c8f471f123d947678ee91f0a0a7413b4051866600c41d88081035610440688143076a1474201801906aa3e22012c33300620ec404081ab01a217b403f822d047601c40128319063a179c2ac80911459009612483b10666014486f81c1080e065c0ce840d076a14740a38019004907061998fbb00a106ae199818189ea02dc126843e81a317b403f8061045a044c1eb40b789de0602030c407000d00c619980310c1e08cc1e1859107020b2c1328219003a02dc9074031a25a0ec426683b106660184133858304be07cc01885ed0226070408b80d106a2078c0d583b51b1a41bc51641ab8a3a06ac78f88ef0c3215fc3b841e389ee17b41c740d182860ed428e80d106aa3c7a0e0c201249e13dc06881808227175c19d40d19f8e072c39f80f10a3a0d547b18f830b6e3e2a030c3b1099a00c418e8319045a0ec419985ed00c2044c0688351026a04bc01a84a3078a0704209921b09be05cc0a341c1997a08f492640d1822600c418e831901a106ae28e83b71e3d06063178d06822700c40308d3b022505ce00c8f2082270ccc9108409044e252a030c031063a0c641cd811300c1051e2d0851d076e0f02089c6a901a317b411a406180620e6c18e8319045a0ddc1d883330d5217b41c18fc70442072c06880f100c2051c1348413093a0f540894147847a4352030c56100c209a402f841280c334ec11e820100c2417c03882ff06260edc1b5403187620ccc0b98031215e0c8413390df249e1332018c3b1099a051c1a78333006207dc118817300a206ac0c081c1033a083414641c18bda0e144904181828e0ccc0288173046200c40fb81ab04d2081c1d884a507aa0f7c14f8149022a23740f181c1030202ec28e844103ca382c7b78ecd1ec63a3c72781bb05f5078e11081e300320fcc14041e39ee23d947068f7d1f1239447678e91053211440df8756835708f492790d5033a078a0a3c33300a205cc01881f7045a0f9c134924f207a08c40d5812f026a00d41ea8147143506ae1188fc701a2072c0788367076208f421f40318762133419981731cda01440ad810f068e1474018801d21be08c411683b107060c040d584a5080a0f7c1348219069e0bf40c581b1050607947ab8f6f1dda401474742fd8a3a3f1c47084250b520bf42358019172d11ae7b88f651c1a3e147778f891f1a0a6c03281b7113110fe1898b968877097c0ad802f003a0862215cf3f08a23d121b5ce0b1ec6036c1b542358ab208d2204c51d244225c478f436b9ec63d5c1b58f3288070fcc60843fd91023e921fcc62509d6443a0abc61102ad07ee323834f05961e9461181c703f648421f9cbfb17a630241f7cc5d194646c21f4c3b114690f9e10c805f22c10f8e81a90df03590f762cd8c0e86ab0d543b8897113da04744f68b4117fa2fac35b8bd48143183c05043db9fd606521eccdc3095d044611980230222337472c826482af0ba40ab430f861e0b721ebc40709490f361658a2e879339b41a343ab82520b241d581c2824304d4090433b8bc2179419d411185d2040c088416582ca270a1dac4e907690f0e2c8854e876b120c1a343ab8a2e02d467841118466452a050c11122950246048834f05120a440508071080e465c0ce921100a107e611681f904c10246048881e870300bc173822d241d0dc63248fac86a707e41038371053d0cf62e990d8835f040c8de40ad815a06ba18bc317151907d600c81f4862f25cc4ef8d4915cd0c4e13e8b9480df0494037411b8c6e046a17fc2dd062509de0338916814b04bc13b40218042029215ac18b05690be64bc9159176d0bb662e8b8685cb383c1e242d586a21b6213ec2d5004609f216fc483002e2b841a341318bc204c48cb4287817606bc05a8cf10a2e02b213ecb7f10e245644a7420d997a286413e802f065102b681680ad041506be0e284f306a2))))) (q (q (q (ReplayFast.packedGroup 6 0x37e4076c03901aa026e42d898680af008c000815e8013002c7a18009005f10346fc400980163d0c02b84311e82026c783802f03323b9c0ce8e7901f606940c58d171a32058475c908d02ce055c1c789f31e8a3cec79c844d09a20a6406d800880af00740058f43081603b402b826481db002c7a18f07005e067473c801d1bf23cfc1ff8f3d0772102c7a381a502c23ae404d81570856066477381670076021c07d808d1e72036c1478853166e0a4c0d4838a81373c1c01781a300163d0c68b8d190a7900be0058f431e0e031433e401d83f6002e005802f1e0e031429d81ca8017026c292802f1e7e11140058f07018a345c68c80ed1bf203740cf903d22ae39e400e805902c2119c79e8eb90e3a0ee40ad90b7094e0fd20cfcd191a2e0314783802f1add03b66b790be813700bc78380c5039500be79f844500163c1c062819d0332069473c8ee7013637e40b0803b1d7200bc0e880ed02cf06e47a28157a12e12d408783c90a3903b66fc80871a2e34641c789f31e763ce414c8b2a805f002c78381a3034a00ba04dc00b1e0e068c0d28d171a321c3c0628f0703a2002c78381a51a2e346420889f3040101ae79f87b507f63d0420d838a80a7101c79e400b81363cf4105800b1d723c1c0628d171a32101c6fc81611cf2014c0e4819f0dc5014e783809b1e7a082c00580531d72101c6fc81611cf201ac25180ed03c207e2076c20b1e0e0ea40058eb91a2e031404d8f3d00a6101c6fc81611cf201ac68c81a1039501ae156842680a70c848328f06805f345c68c870e8017026c79e84071bf23c1c0058e470416056c0158207018a077a005ce471e0e002c10581590056081c06c8f3f00d63c1c15e8e7900822c44773818d02b203dc01780531e7606dc32b81e31e6d014e0ac802b072e0c0c076400b894e082c04d8f3d1c8e3c1c3088157041a39e4020800b031607dc7a3801b0032059c0768aa909863cfc029919d1ea6304c7a0845f0715059e0fb8e4701363cf4105820d0016062c73c804102ae129c38682e700a73d1c00d80c51e7e3d4c7a0816700a637e4670838b041f0abc22f876c83ef026c0fb400b9cf23c1c0628d171a3246ac0e484c30976002c29f80191e8e093c3298312841b026c79e80230206007a105c09b069a3cf20efc039120a199486980d901321c640c585250395077633881de8137026c6fc8e4703ba19cc1d9409b88220804723824d1e5a026c37f908707723cfa04dc04501b219cc04d42078892111c7a4817f1e8908067a381ff8b7e3ce20fdc40d1e8507e6011813e83c702148078f4901320a9c7e54141804605020efc66d130d040648086c281e3111479f40c5818a03a478340c583be391c79f80c5018602fc6fc8f0702023ce407881e303ef101479e41e38772078c4c341eb894e26820f1c0391fbd03c60788f430b7e3d1a0efc0e31e0d0776333898681e303c478341d9896a3ae20eacc8d191618e208ac5a11f19025e0d8826b0695023e17a8577011e1db408a40118bb6189431580e1041241642d0851903aa01f4008829104b6096404b41d583fe41da0e3d101038e10bc43a41c787c2474a0e0c11d07b635220d5c503066a0ff20c7c5030dda270a0c0c02310e1007e2518be4802b007c7f2400588a615bc6918da9002a001493383f682e7133c28e416f826a01c20a8c1f3043504a60f5835c823717fc1838cd91ff90346366850905e217148ad40b781f2054205ac35b00ed02b6035808b089642ea052c297209902862818ca5138502463429069095a11443d4905a810336840e8405180ca01ac703404788b616a2000c3330002011c2ca80510c8e131c04083e900320244050824d025204fc0b740a190be09f2048c3331e8e17ac180826704ca383413f8f590c4641d433189871ca223ac7d5805681030ccc170886d03f50146028859506660c0424983e522f221d42d08081014200640488f471eea3e347ac86230d62193c052824d1eca16dc2068f84814b383401f83d0810309ec1d3404780020ccc1168233008e0904124823b00fe020442f827d014a014409481fb07d1029642f827d0da60ccc26383e500e202dc0038225028e04141e3404780021b4c2f58333008e165418d80a5027e046c26686470756071c23880ac814b0ccc2ca831b09260f940508019012238347ba8237007e3d9406d80790cca193c1e840a18da628d2048c27d07d6157a023c23100021b4c19985950636011c1f480191d22133432388130e0621f414340518da61332023c0010666165418d822d07ca0144023820f000e18bc31b827280a30f94263801704661b4c1998146808f24ac13e40018666009432380510122000409f811b075613cc0e283e3041646ec174833d064d0006199809100a200941d880a1010202941bb80b501760344165824d04b60e5c1c68001075613cc67881ad080e030422e902d220a0c7c07b804702e615e2023cf491d263e3479a8f811eee3d6c1c5804707760762000c0a5004a0ccc028809101420ddc05a80d105960ec43b78001003205be40988f88003096c15f80810176110405a8073060214fc63f8e7920fe3a3474880010226075406c816f0aca183c7588d211d163a04060874b03be28e42868e8e82df39e4745856b1811034619983b10252034400c8d7d11f103461998383060214fc73c8e831d1a) (ReplayFast.packedGroup 6 0x14e24184e1002e458c8854051823e047451f40498bee0b8c326912b08ca10547ee404180aa04140cd813a80630be40c0402789f20d5c0538097004d00be93e8a96803b036c137803d0d7d004e4178f168013030c15782ee800700742068df9001639e401d801300063d0479f800924e900760098f3f00063d040058e7900123d0c3da90710cda00746fc803b040500760098f3f1e86101c20880591e8d004e00e84a71e0e004c00580c51a32056c015810f021a015c047401d894e3c1c00980031e82002c73c8009031600746fc803b02b601ac736810f1dce00bc29a85411e8a3d0c0dc84d101ba1fb2017c031034100762538f070026000c0058d171a32057c736815b02263304773802b0002395426584e71e0e000c7a080090a6a10447a28f4709a200644b740139e7e3c1c0628eb9002600742568f450312062c017808d081a10447a18f47040216cc0bf8f48805f391c2068040803b000c7a08f3f0f6a000c7a083bd08961c1464c841880273ae479f80031e82002c73c80091bf200ec009802f0f69004e0098df91d723cfc25384ad1e8a002c73c803b00063d0479f83bd0896002400e8f4301ba01dc331869f0831007679f8f0700063d0400481d300a2133c21a84171c8e00743894013801639e46fc803b1d7203e40018f411e7e112c78380091e7a004c0248f45094e014c7a181d3099e105c389866700f5014e0018f4100124304331869f142501467838535018a059a024c0490ea600be38490711f8619b4058921280073c1c06280511c8e000c22b8431005d000e7a18f3f0012000c79e80531bf2430433190690cce0374032805b045202ac75c8e6d1dce021c05a81b91e8a117467f40b5888a024c06290bb052602ec22f859d1e9102ae222805b00d600240018f3d00a637e486086630d0a199c06e8065018a416c7a285350a2208747738293010e06d485d406b801601ac73c405380063cf42088f3f1e8e0ee422281a900a60fdc1c580ab0d0a07fc0498009018a083c0bf8eb920b63d12055c3b9001639e402486fb079d016602c8f3c80b7000c79e80090156198c860805b1bf102ae25380031e7a41a44d08f3e80b7129c0018f3d08223cfc7a3805983522682028c0031e7a014425380591e7e10347a1804101b22684222818b216e1c748d08fba80b3014404a8df901aa37e425380031e7a002c73c80091e7e02d433190690d0a1d4c05c842b24260762028c00b000639e40288ee7031a01042068df91e7a012402d405180063cf40058e79001239b475c80f903ae3d1479f842b0027416c256868f20e21d4a001c00b1cf200240018e4700263cfc1ff8f43008203640c68f071dce101c6fc80b50cc639b475c809103ae3d12001c3bf001639e400480c500a210cc02c80ab0316101c6fc803b07fe3d0c06e80770cca1a0c00183f1092604ac035c0f901f63ae47368ee680071014062843303de482c001806b00b2031421980ab08ba478c8b9406b886645f2020c04102ad016e00486bc8083101c7a18f3d001639e40208f3f0d8619cc37f83b9079d014e0058e7901f203ec75c8ee71cda07ac79f40519e7e016421980c5170a07bc1df84a7001639e4004840707fe101425e8df91e863d1c1f8803b01ba111490580770006198c07b906900a601ac75c84b523c5004e253809300120314042840707fe101479f8df900a23d0c7a380dd0eca1114331906907ea0fec009838b00a6117c75c84b51e8a1db401b829301a63cea029c0090cd23f0c049800b1cf2031492f905b1e763d1410e80c1055a3d242db8f38805f1504239400b8016131c0fc802f1c8e0674783402f9e0e00bc0c5800b032e071477380531d72130486f40538a8237e406a8065010a3d0c02d80f100a5016e6fc80090cc61d92029c1b500121a140b686a10ac63354149836906020de479d402f80a6016c06c80d5005e3d0a02dc18b0016149402d840d1e863cfc222810080b7062c0048df9085a3d0c2a08f06803b199c3b2400b8012007407e8f3d0016016c0c5813d0862391c02286bd005d04f600e819f001703f479e800b1e820504081805d1bf2068c09e80552056391a0d1c0fd1e7a002c0a0805d1bf200fc004818b03461af472341a38282040c00580232375050675c8f4101fa3cf400e8009081a37e479f844b0a56007479f84a7095a486c7a240fd87fe007202ec103009e050200ec01d1e0d016e00581f8803b3d0c0058009018a016c79e805d080e37e479f801d031204f47dc8f4501ee3ae425680fd20b500767a1801d1bf1016e0058f3f00460ee409f818b033a391c02286c30c7a19ca00ec009031606742168e468017002c7a184930012128c2508f3d0992068c00e8df908223cfc7a3805b0352069411441a987721c1432790871e5a09340ff41a58b0a25ea02dc05b10ea45a200ec009007e007486041a389463cf40058f430926002479f83b9034a37e401f81a32181069600484c912a210441718f4683473ecc332400b801612f40d0921b09bd002e005819f818a067a0d0c0090a3a25c47a2419f88ae11ca0b3c45908e5002e0058f06803b3cfc332864f0305002e27a849300120f7c25e8f3d245e437c75c840d081637e47a38f3f007e060c37d867120d2024433687e71e8a32cc7a4817f1e7100260058f431e0e03142a081cb03160024723801d02af)) (q (ReplayFast.packedGroup 6 0x117c67e8c351af6073c6bb40bb81d617a46c182e3182602ec0018241186a002c31985eb0c6a172c31685e90bda17bc0178025133e03f41d08ae121be04fc6318cbf1942062c0da80ff130e198c0b681790caa02e205dc56b1ae500262e685c9038602ec6378009025903ae2f480eb0bd63032075c23f0bd20e8c0618301057e17ac00c80971a561dac34d908d1b92075c15182a507123e9c5b840e581de0722021c1c50999002e0758043047e090c00582c901ca30d411b8cfd007a159425385cd1ae644d4670901d1af503ae00585cd0335039600585cd0482096c8cf40698c6617ac31a862d0bda17bc09f81008087002c2c881d91092002c2b284a70b9a01a407982d301d603948cf823f046e35ec61a8c6319fa35cc0218ce081e717342e480cf001101a642485cd0b9203cc034920905a507660ec81db058a0dfa0edc1db03b21c420efc24f1b05076e0ec8d6d0bd201b441741d9937e002a023c5a1008d04b62e485d10bd20ab41578323105e15e46cc400b8016096c12c824f094e33f461a803d010b102c2028d731af60c346b8400b8bd617a40ec83cd03b2002c2f485a103b5011e2bc8d86801717a426081d90bda17bc0ef81e1010a17ac2f485ef0bda18d4012862d0c6603f488382c5059a07646098d730ad6159c0058d87056609040238793025907862f481d9182608fc2d087ac83bf17ac2f481d9145d076e2bc8dd483af360c0eb8257209a312483a803d0cc624120ecc2e30b4237542f58c070bd60f720ebcd0b0496360a0e9c4ed014e10841e9843c83970e7c2d88742837318248f341b3a27621c20d4c871068a2ce20d2c02313f1068e278846d04d9068639586d505ae076c0a7830b0ada12c2087c10f10e1067e1b7861b0ec244c44fd419b8b22467a006c351001a0ebc13881c283272cf476e8a4110f229f206ac0d510e10046278801120c1020e04183ec81a7020c069418d810635320c2c08310a505fe0418ab082ef020c67d4175810633d20b8c0832175059e2c4914882af0c0c290405180a219ba0a1c9dd22762eaa0a0c2e30c321d843669119166504f6501898d0bf20b5c91a805682770d8456e4051856a014408589d506c223ea085c953158e272c2308ba281a3049406840a98aea0bdc39d40898216355c0c2407f85c63032030c07f00c1021e04382cb0112356c20685a101523d9c2df8f86815316cc2da8f608113021c0448d590ba63f046ad86450706101c7ba8c23059604ec7288045015104ee2f484cb10c23eea054cf651ca202a415b81e704760a2a054c003052e132c372818b1f7502263228c9a810f3f046ad8645069e0b2c2d183430456099a042c13f039a050a029c3eb0abe3f5410882c100a602a2041c085010618741718082810b008c43887610dba4334435408391da02143f080870112020c61086a321ce0d24435408381062212042c0830109031609290ee811704945d84085811602140438023018a1fcc3d187ea818b02143fb408b9016021644a81c711a5020e04184cb11cd020e042808311ce008c09d808b027a050426484c50189050639c8699219a132442a413d8992205a045c8710116021c60a87390d321cdc39291a3219a1e7a09dc13b098a22b209dc7b1104204ec264889e827734d442e40c5810e022c60a8f971139021604188cb117a1314458847d010e022c01184d710e21ce434c90cd1671020e473802301061fcc1fc8850810719142f4808305aa21c40438085219a1b8433c81930275020e04188c9018a229486686990efa12fc4768845141222d2062c6450bd2205c25f80c481071894041813d11490316416881d05aa03143e5413d897e000209dc7d707f21f12099c023148904ae6448c7d0b6e323a078c0f110e1047e0d98113a0fa0a42009c37b002500ae016802b006a464c09d410f943e456448841019afa03f663f8c810c71014647b8051135204944c840f186ba2ce2012c2e3022e0364011802f023a27ac080811701b2008c017812501e2047417189eb097a006c0878bd3029e2bc40128b6f01fa12f45e98113044e3f3a089cbfb17d213f42dd878e804b0ccc012410f81e2043c07e8bfa821f304c4f584f7097a2f4c300810f094a005c23a8be909fa0f648df410f87be2e5a012c023038a00943128146821b16140fa814f179d04065178caf172d03f626380f1a38a2ee206cc1a512ed035688c8b38818b031406a850317ce05c454d87170db616bc62340c581aa03140d58c0d19522db41fc8a2c81ab031406a80d907de02848798ca916e60fe451940d981aa031487983ef17da05c419691cf0e2e0d7c5b986d315e9035606290f303560fbc60940c5818a035428184a707de036407889ff0ef619fc17640f197262b042c68fc081b303643458b4c81b31df434d91f71699031606a850307de031406c8ca9169d03662648b7d0da625342ee8ac2818b03540628cab09920db41af8abb0da62d2a06ac1ab173d031628185fd018a1d1c3bb911e818b142441a8fd2805342ac01440c380460d02060c5f72255027e1ab809e817306d47df406b861201aa05ac13302e902c627482de81570cc42e291d6814b00f40bb80a4812f006430e408f841221b413e407785961e941048aa480d713d4109405b803200bc02d8c13024a069202dc019177101662ca821080af25e44a7886d1221) (ReplayFast.packedGroup 6 0x1940148c9d00ea353c02381531976066466b40478006062c2f685e91306352c25385f7099a335c87f8199072614d44a38cbb1ac2141405c40298006352c023818b0006352c63e816d1976443407d80e30052353c15181b701a61d640c68d611a660ac46b44037803a199486986670cc6019400186330c6a352c01b8c7d02c2335c64e80470096038c0148d4f0546034c6b0872d031214d4199918c8097000c63e86330bd618d42f685ef036235f2023c0030b9a172c84080891252353c22281751ac100de00185ed0bde04fc0c5803718be00e404c40378bda17bc09f80030109007600185eb0bda17bc04e8d5314e6261c03c8cf918be00ec63e8d4b0152441c09f80a703d900260018005003a17ac2f48009006e372402382390c6a17b42f7805f05220a24283805b191204fc0ce8ce8808f00140048d7a806f091c6bd4009808e091c01b8003001200742f586350bd217b42f7804b0a0e0c4418a806900be016c14885bf000617b463e86f9010b067466b40698006001493c8d651a163654658803d053206ec2db8dd5214a370422181848097011c1238003003a18d401b82890096017e2f585e905c628ba025c0031aca16dc2d08dd4808f000c2de8d4a806f007411c823d1b060b8c2f480468013012c6248003001230c200ec03700d216440018005003a021401b85650c6a37246d984131b0608e4048401d800a024c1178085006e17ac2f785910826017c6858561003a3512049c03700d102461488d0b0f8200f45928dc101663552042c037000616446b2407f837605c201bc003006e00142dc8d5c806f159400485bf000a160c6d68413000649e401b803d14e62d143328dbb21a61f0406b8c6c806f341411c8d7a801300142df8c42800b00142f485eb00fd00160028003006e0ffc20580091b4a31246b28db3164a198c8348085094e429c3a9856508a2114c6e787511ba902162058c49000a0ffc00480031aca2c943319069006e17a42f680850a621332042c40b1b660ffc6d283b91b9e11441fb83f50aca12b4658808508b61cfa042cd3b001500de01b840b189101a6624804b848e30d201bc0370aca000c2e685c900960ffc205857d1b66454c6d28d6505720ee406d8a730cc641a41fb8e7b08a237046e78093019a33ba025c0050816342a01bc0370b4200142058003189235946858d951b9e375406d803d053206fc22a8184807f000c6a98d5719f205ec6894037800a18cc2f48459006e02fc06380c903460c4c474403789f6001400180370012102c6d28c491aca342c6ca80db053200fc29b80790cc6199433390690d3e434c06b8c73111a37046d980ad04ea39ec20b81bb036e180426a403f881633ba004c0091876012c6134037880200140018c491aca342c06d803d19de033429b82cf00f210d4332871518e500161ff800480171eb43ea4005800a160c00585cd0b92469c0058005017617a42f685ef047200fc00c8c13013e15d409f8103006d00fe00585e9000a17ac11c85ef005e00fc05d81f3000617b438880910706304c04f85750206307c64e8069194d00fe00580050176160c0f985cd0b9217a42f685ef028a00fc61e8c1d047204fc2be8085185502ee2c185eb0bd202ec012403f828a160c2f585cd0b9217a401f80bd190a469c01240bd9b3a160c0f985cd0b9217a42f685ef047204fc2be8d1d010b00dc048856b182500fe2c181f30bd617a42f7803f0e2202ec11c8025005e0244042409f990e15ac63d40918bde17ac2f4802f004a2be489340858706000c2f48c1300d2355c2b58d1280d317ac2f480db165a19ac36482c305320a540948b3e807f05142f485ed0bde00644c18161007e00dc09f403f8bd217b463b8541099a173c1998372806f006400d85830c6617ac2e685c90ba217a42f682390aea02a42be832b020a027c60987ad08b600da002c00b000618cc31a862d00d202146b28da51b6600fc1dc809103aa00146588239017a199459240bd8006359406d8db30b9a17242be8d2b0f66375405e8d450e36316c18080f702b102f622d80bc8123000c6b280db0bd617b42f78239015204fc695857503162c9407b866518b6434c6a28099050631ca002cdb30176001411c8d2a800b05840018d6501b6481c33180911b9e1a1407c800515ca37543a88d94817717342e491a6810b094c00540698016094c6244043852e24c4592400b8006002c2058266801708f40018d4b0b76360a004c03f007a3402001c6350006006c004800b03be34a2005c8050005002600186350bd6092c6948802800702ec00180e5074601a2001c0bb01de0024005825b00860964121824f186a000c67e81d1007a102c2028535010a35cc6bd8d711afe12b406e83b9194205fc07b815a8087002c2f485ed008502ee004825919b500262f585ed0bde002405d813f1afa31da05dc0090176095c0758cef047e002c07f80f31cda0402079c0bb04ae08fc07f800901d633bc005910d01e6040660f8c2b0bd617342e485e9020230f207fc009017603ac677823f001617ac2e685c90bd2334407f80f3192a338c080c57d0ad6043460940ff8c6618d463b81ad02c239b464a40f38c6618d42f685ef1cda06ba075ccef0bd2260c2f580190e220b2c48740bb99b600262e685c901de03ac6c182e3001202ec2b28d730afa454c11b824108b6))) (q (q (ReplayFast.packedGroup 6 0x131c1ef80170f9a18941878015005600dc43a8107027200bc14f840b21aa030c0c34037945a12f41ef84c70056008c00b84f50b2a487c90d80528057008c00b802780820ed2010c3df0816157a00cc0a7069e13d41ef922f08d2005c0e98121025e047c01a400794fe276428f8b288003131c0008117000e12f401c80970ec21b34352802300320254010800501e221c41ae8063032a26da010c0230002006402084bd0769006600081170072025c3b4867f0ec21b3409c8465004614bc07840018046001c25e84f507be48bc01c80190002025c3b086dd098e005c252805701ce073400285d70bc217940138411081610dc20a80372442091c129832b06b200ac0388021145900ae0f8826b035203046c48b5c804f13d41ef84a5090e001c25e922f0072006400084c7039a015c013840d02b6113a013c4f507be12942eb84bd245e104c015838100c1001e02c84c7097a0f7c01c80970ec21b74366804709ea48bc011887101e2035459c811703e6005c25282dd004e175c2f085e5223a028c003822d03e2411c01b832a8003008c19981190001011e01c80970ed219fc1ef8a2d0852119429740458b22451a021c3df1e32124c09c8e3d081a01146f58f1b03ba060a01fc3b71b0100f651280a7005e118a01cc3df007221d42648c0c8073132451a402b866e094442f83df09ea00ac6064037a1be056c24384a4805712f4199803700721684307803d098e00aa01ec4a5081a17841ce402b8b42013c86f8023048a46d4015814922724604234845f086d00e601b86150666006420884c70c9209143538db51b4e3434696817b1bad00de03980970ed21a54917802f081a015c5c88245006e018400b84a505ba36bc8c58285019e09e201bc11702d100be20681388053008c087401da012208a005c60b0a2500262cb8086800b2f9c5138005038e2e32002c96d0012131c0148181000a45645bc400593ba060400e8005001200a45f99159001645bc56383e1012e0a843b08095224100a600484cb17e100160028b64801745645d44009800a2d945f9800900462934542835f060a2a1c07089f88013002c4ee8bf30052002459a913b03562c6c25e8b2280130d7c40787d3005e00dc3fe8a2900122e3a01bc2e317e100be0028be9012e01b2014cb3305b20d7c0dc804d0cba07cc4b4858712d5002e5f08a2310da2e2a002ca270016008c002801114c200a45f8800b00220c4c0f98bf30be60502002c00500522fc45f9801900462a1459789db029a406a005cbe300522fc40c0800500322fcc01c91e903e60c4c80d8117006e00bc495800a807300dc0148bf117e606ac5914037830212f4017c02902862fc2014c3b1000900960688746803b047409289ca8013045c093806b175900160028bf10012008c00e8999036629aa00ec1430013007400482e3004a01ac08b8181206e2b8a012c31303e6008c53090dd157d007609e81a48013002456f400b83562f02004c2e300462a144ed9037023a25a2002c0230992132c2628bf300a20604085800920060012004c4c9098a0604085802300a22b444ea895d05ae07040688d4906ca1a4c368804502d219ec1d984970ce611ec31e400593c2259c155813a800700a4004800500160944001400b803a00148a986330bd618d431685e90bda360c012805d01f9000e0028407003a000c0058dd4800700740029153081a000c2f585e90bda009402e812a801700146d98da51a1609140bd8d2a8013002400e85eb0bd200a48a9800b098214d467780d9006e16d400185eb0bd232746ab810d0ace304a005c029003a454c0028003081a101c2f485ed099a129c00580e903a200bc6ea8cb11aca37246d98da51b06019c14d80df088a26841c990b700fe3652017c5e9000a01cc2f585ef004a267c01780d9007205a2005ccef001600de00e8cf28017001400185b51a960914128803e80130024002800b082200740018db31aae16d46db400b800a101c014803d003a454c2e780050bd209140058c1317ae23bc30d87690d2a00dc65884ad1b9d00f600e80031b0e32846bf8d7b1b0635c46a5829b037a037c041403981a21a4a00ec005003a091412e85cd0b92247a01bc005080e001403985eb0b9a17242f4840d073a00940b480d880531044002401d800a00742088d82803b000c6a580090b7e35ea004c40d000b0024002801d0b7a33a2004c029000a00f4004803719110026021801d000a002401e8d25052e00e4001802924f217ac2f4803b004a01e46e4866b04a61b2468280a50602030c1c182c280870014004803d1a4a00e4014801d0b9a17a42f68565033600dc6448043099900de00192790bda17bc09f818b033a00dc63640438bd617a42f685ef0076010c18080c3038a35f201ec5bd003900e6002801d0b7a35ea01bc039013500a600e80050b7a310a00ec005000635746189279003a199486986630012344c01b8029022e011c0c5804b19f2098c01e80030bda17bc2028d531aae1b0c1dc8c5f02ee03dc8dd404b8bd2260c2f788710006352c2f585cd03e6094c6b280d90032066c48d9126808f00a42f685ef027d00a600280031aba30c40048d1324f200dc2f585ed0bde31f40148d7d0006317c0c5909a8053000c0028d5d186200246899279000631f401b85eb0bda17bc6be8003003a198c0b686850cce) (ReplayFast.packedGroup 6 0x82401181f310e201bc50f4049800235e401981fd0196157a00ac04d0092000400a8d7903e6008c879887103962b12024c0150002038451b4015802a00745eb40158052008c00a801d15022f340108965174e007e06886f10e8e221a00ac01d15ae0d8c1824001803a00a4010804f002a0124025802f0056007c43d8dbf0001012e024802300520084025887117620d845e4404b809e01240108011174a004402540498042013c014802315962b9c56991ed14810056014804f125a00d4011887112c200544b985030091013e011887112fa00745ea8af300420d845db404d803a00ba025c023018a29f2024c2d706c6471c76f8151023500960128528808f166c5ff400ba02231e2003c00b000d000600081328087000450a404180020b1a01fc001032100f60008b728077182c003403980022db2018c001156900be0008b5e805700045ab401f80022da200cc0010399005600089428027000455c400f80022dd2006c001042d001600291990019000e00380010996000c72a8f1c8007001c01584cb098a00547c180190006003c1808e090026056c765801f1d1a00ec05b905700f5007e00385970046007c209402b800e000426584c5042e3c72007c0070002132c26280130056055c0078f6c8057001c2cb84131ef2132c26280151c12004c0118f830032000c00f815d1d1a3b2c01d81bd095a0eb403d4019800e0004265802a802b004c00c801480273c7400080071ef2165c7c280130ace3e1c2b284cb0101004e00384cb00260004015c1cd1e39004e00380010056165c7c2801b099613140178ecb1e3a368c8b58cff02be056c5598f830006153c009402f831600ac704814504463c740ce80ed1c9900ae78e80070996000472a40298996001a013c4c3000d002619b80068003001c19f8007004600ac01c84c5216a175400480010052466c013400180120004017890c80130024003402f800e13140178961000e131403b890a805f261400390b50baa1314018802b00460084322802f0ae60ce44a683592336308c487402f800e00bc85a85d5004200ac011859b236205943bb83cb0a1245fc6be9016805f008401e8949005e255201ec0070042165c01580871316001c01080230056165c000813f0062060408e8e911cca3f1c1be85a90b5a3a4a01cc3b1000d00de2fd85fd17ad00d62cb80068057001c2cb802a8067164c003402b800e00ac1a88087192613e450d402f87c200ba018d175000d00be00391a50b2644da016c08b10e100ae00385d31ad500a64fd8a05131e11845104027940227d450b8461131100862648006803300648f889748033141400c401d898a001a00cc4ff12bd005e2c78006802b05cc7c1401397ae141415d40018996004c26580008023140c1b180aa800b1384002400d89ca0012000c001001a00446064013800228d2003c001000e28d44368b9e801b00045cf400780023032001d1e30009000600180070002023c50d40038006001e014808f0061000e5ca80018992000425e8013000a000c26380070046003487982e3016a185c3b086cd01ce045c078804910e23fec8068aa2801b000425e84c7000e0dbc0018013004600141ef84f503ca186c3b086cd0db6005a003c023001a43cc60984bd000202d400980050006131c4c18871000e278c5748bcb1a9211f40d086ca800f003425e8013000a000c4c1887109ea001c27e82a9082a230c232840b0042149c49f81f3217a1d1a006c4bd0002260c00a8003898e016427a83df000612942438057000212f400980050a3a0794006835105e6029c517801d0ebe1da4395867f0a522f2457388ff17f9000e0098001097a147402c81e5001a000c09b811707be000425e8019033e0f7c0018a2f003300cc01684f5014e0d4c86a400d86f6009a001c3df0026003427a922f0272102c2598137026a04bc1c8840d006a12f451681e50006004c25e851d0002118c01e82e50c92184c16581091ac5003609a812f011a00d409b816f00020bac08b83df002612f4006801906f604c42aa8fe1072a00ac0a3400d8006004c25e80a7034e0674046800107be0034313802f0bce04c4516402f826e029c08b8001097a184c879802b21e628ba013c0c3109a3dba006c6a700fa147420e800d018601b401f4019826e023409780a702de00041758013097a14741bd80190d52009c02c81e4804f118c6c08411048a095c49380ae8033000c00084bd0c4e179c1ba8612802f0c5c7ec8465086e10542698f950b8a29f44eb923512c1005654b8af117a611844f54013805e12f41ef84c70162189400084c70032004c1a786a7002a00dc1d280170272044c146840b0211005e26383df002e12f40118026806f0f7c00b8015065e131c25e87cd00860154013815501e9004e03680c3039a004a00cc003098e18941ef8019005f0dd400a402b85c618743b086cd225221c200ac3df002e131c25e8023004e005402c84bd0002184c02b8023016a0f7c00b8117098e00ac091802f006e0ed4192843902d6065c20f800d06b200e45088bd315e20b6c36f8a9c8073186c3b0875f0dba1b540c9403780060f7c00b812f0242131c24187cd0c4a12f4234840d0816486c0e184df04c610840f48034805f168403680c302f900ae0018015098e18941ef8019885200641b84015800612f400086130046)) (q (ReplayFast.packedGroup 4 0x2baa003c0210006001c0008ace800f000c00380011a6a2ab2003c00300022b6a002c0030002004a001c021000600ac16b91510796010c43a8038800743bc0108003000a3fd436686f10da219fc5d38027110e2ec2002c0211fea1b2c36a814f111e316459040039fea1b4433d86cd0de219fc3658fa31b7a00740148887042a2f32000c0090052000c0028001003a008400b80070c5e18c40888233008a01049284005800600040b38021004604fc00c814a800700740108003001a008c002800b10e2003c28191ed040a1e3c2de818e801f00f4050400b87de25fa002c98500060034011887100422efc0078dbd0a121d1c45d87288007300c006800b000200cc003862f0b42011c08a801b043e000c2af8fd5000a08dc2dd8f66800b1784000803b064e0b44736800480070ffc2dc8002801b002c5ee8021006e2f5c017800d0b3618fc49d400d806e2f5c0178015001a166c31f8b18802b00dc5eb802f0046166c31f8a4a801b00bc0008033024a034434986f102c60e1c5c4814506b248a4648400b97a200d40108015004613ec006800b009225f45fe8bb7004a2a62024c59b1e4500d601a8c0f0a062fe201ac035002a3dec7c485670b423e2a00ac02317ae2a4c5fb8c0b12ee47b40108bb48003000402482091222000401080150092) (q (ReplayFast.packedGroup 2 0x1bbc1828fa3223600740028bd701c22872003c02110e2000c092803e8007000c0c04005804200ac56580111749000e0028003000200c2002c005000600045034005803a0014001800700021f4c5514007800e000c0008d35158a21b45534007800600040108acc800b00840018007004e00140008acf003e) (ReplayFast.packedGroup 1 0xae008c0008021000621c40928bbf0042001c4388003024a00ac014802d070e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32753 : (runProg 6 (evenMask 217) (s32753,get4 s32753 0) p32753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h79 h84 h93 h99 h100 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s32753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4222 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5211 u22 22) u38 38),Z897,Z897⟩,⟨(R u100 Z1856 100),(R Z5846 u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z3032 57),(R Z6819 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4452,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1105,(R Z5389 u127 127),Z1105,Z1105⟩,⟨(R u121 Z2112 121),(R Z6132 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3390,(R Z7108 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z5511 u93 93),Z1341,Z1341⟩,⟨Z2406,Z6370,Z2406,Z2406⟩,⟨Z3641,(R Z7406 u16 16),Z3641,Z3641⟩⟩,⟨⟨Z632,(R (R Z4897 u76 76) u127 127),Z632,Z632⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5715 u38 38),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2665 u99 99),(R Z6560 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3899,(R Z7758 u28 28),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4283,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5279 u22 22) u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5964,Z1902,Z1902⟩,⟨(R u108 Z3117 108),Z6890,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z290,(R Z4566 u50 50),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z5421 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2175 108),(R Z6194 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3447,Z7179,Z3447,Z3447⟩⟩,⟨⟨Z454,(R (R (R Z4795 u53 53) u76 76) u117 117),Z454,Z454⟩,⟨Z1388,(R (R Z5550 u93 93) u127 127),Z1388,Z1388⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6424 u99 99),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3707,(R (R Z7451 u16 16) u28 28),Z3707,Z3707⟩⟩,⟨⟨Z691,(R (R Z4948 u53 53) u117 117),Z691,Z691⟩,⟨Z1646,(R (R Z5752 u38 38) u127 127),Z1646,Z1646⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6612,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5321 u50 50),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6939 u16 16) u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4642,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1202 56),(R (R Z5458 u38 38) u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6256 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3522,(R Z7228 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z490 u76 76),(R Z4831 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1443 u76 76),(R (R (R Z5576 u50 50) u93 93) u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2498 108),Z6476,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3755,(R Z7591 u28 28),Z3755,Z3755⟩⟩,⟨⟨Z798,(R (R Z4987 u53 53) u117 117),Z798,Z798⟩,⟨(R u65 Z1694 65),(R Z5790 u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),Z6666,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4048 u76 76) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4394 u93 93),Z87,Z87⟩,⟨(R u84 Z1018 84),(R Z5365 u38 38),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2023 71),Z6060,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z7070 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z5483,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2344,(R Z6316 u16 16),Z2344,Z2344⟩,⟨Z3595,(R (R Z7300 u16 16) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z548,(R (R Z4870 u50 50) u76 76),Z548,Z548⟩,⟨Z1559,(R Z5624 u127 127),Z1559,Z1559⟩,⟨(R Z2611 u118 118),Z6522,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3859,(R Z7692 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5038 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1750 100),(R Z5817 u50 50),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2961 121),(R Z6749 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4248 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z903 84),(R (R Z5221 u22 22) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1860 100),(R Z5855 u50 50),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z3047 121),(R Z6843 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),Z5395,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),Z6150,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3425,(R Z7129 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4774 u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5517 u53 53) u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2417,Z6392,Z2417,Z2417⟩,⟨Z3647,(R Z7415 u16 16),Z3647,Z3647⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4926 u22 22) u38 38),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z5721 u38 38) u53 53) u117 117),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u100 Z2695 100),(R Z6568 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3939,(R Z7766 u28 28),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z5290 u22 22),Z943,Z943⟩,⟨(R Z1921 u117 117),Z5976,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3198 126),(R Z6894 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z294,(R Z4586 u127 127),Z294,Z294⟩,⟨(R u71 Z1158 71),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2200,(R Z6208 u99 99),Z2200,Z2200⟩,⟨Z3456,(R Z7191 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z460,(R Z4800 u76 76),Z460,Z460⟩,⟨Z1392,(R Z5557 u93 93),Z1392,Z1392⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6440,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3715,(R (R Z7471 u16 16) u99 99),Z3715,Z3715⟩⟩,⟨⟨Z699,Z4956,Z699,Z699⟩,⟨Z1652,(R Z5762 u50 50),Z1652,Z1652⟩,⟨(R (R Z2876 u120 120) u127 127),Z6628,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1006 84),(R Z5330 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),Z6022,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6964 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4659 u53 53) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z5466,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6276,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3550,(R (R Z7250 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z497,(R (R Z4849 u38 38) u76 76),Z497,Z497⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5586 u93 93) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,Z6492,Z2507,Z2507⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5011 u38 38) u127 127),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1706 u99 99),(R Z5796 u50 50),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2949 121),Z6682,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4058⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4406 u53 53) u93 93) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1022 84),(R (R Z5372 u38 38) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z2057 100),(R Z6076 u99 99),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3355,(R Z7074 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4716 u53 53) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z6330 u16 16),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3610,Z7341,Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4877 u50 50) u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1564,(R Z5632 u50 50),Z1564,Z1564⟩,⟨Z2620,Z6530,Z2620,Z2620⟩,⟨Z3863,(R Z7733 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5043 u50 50) u53 53) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),(R Z5826 u50 50),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6780 u16 16),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4190 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4258 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z907,(R (R Z5233 u22 22) u93 93),Z907,Z907⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5862 u50 50) u127 127),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u121 Z3060 121),(R Z6864 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4518 u38 38),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),(R Z5402 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨Z3432,(R Z7135 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5534 u38 38) u93 93),Z1372,Z1372⟩,⟨Z2425,Z6404,Z2425,Z2425⟩,⟨Z3663,(R (R Z7424 u16 16) u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4937,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1637,(R (R Z5731 u38 38) u127 127),Z1637,Z1637⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6584,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,⟨(R (R Z3982 u22 22) u76 76),(R Z7831 u99 99),(R (R Z3982 u22 22) u76 76),(R (R Z3982 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4314 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u126 Z3203 126),Z6899,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4595,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2213 u44 44),Z6226,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3500,(R Z7199 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z476,(R (R Z4812 u76 76) u127 127),Z476,Z476⟩,⟨Z1424,(R Z5561 u93 93),Z1424,Z1424⟩,⟨(R u108 Z2485 108),Z6448,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3724,(R Z7522 u28 28),Z3724,Z3724⟩⟩,⟨⟨Z703,(R Z4966 u93 93),Z703,Z703⟩,⟨Z1656,(R (R Z5770 u53 53) u117 117),Z1656,Z1656⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6644 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4379 u38 38) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,(R Z6999 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R (R Z4678 u50 50) u53 53) u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1225 84),Z5473,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,(R Z6298 u16 16),Z2310,Z2310⟩,⟨Z3569,Z7262,Z3569,Z3569⟩⟩,⟨⟨Z514,(R (R Z4857 u38 38) u76 76),Z514,Z514⟩,⟨(R u126 Z1542 126),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2541 121),Z6500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z7630,Z3789,Z3789⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z5017 u53 53) u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z5803 u50 50) u53 53) u117 117),(R (R (R Z1738 u36 36) u38 38) u50 50),(R (R (R Z1738 u36 36) u38 38) u50 50)⟩,⟨(R u121 Z2953 121),Z6704,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4066 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5377,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u100 Z2074 100),Z6092,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3373,(R Z7079 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z369 71),(R Z4730 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5497 u50 50),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2388 126),(R Z6344 u16 16),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3615,Z7369,Z3615,Z3615⟩⟩,⟨⟨Z609,(R (R Z4882 u76 76) u127 127),Z609,Z609⟩,⟨Z1574,(R (R Z5642 u50 50) u127 127),Z1574,Z1574⟩,⟨Z2634,(R Z6538 u28 28),Z2634,Z2634⟩,⟨Z3875,(R Z7739 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z859,(R (R Z5052 u53 53) u117 117),Z859,Z859⟩,⟨Z1763,(R (R Z5833 u53 53) u117 117),Z1763,Z1763⟩,⟨Z3018,(R (R Z6786 u16 16) u99 99),Z3018,Z3018⟩,(R Z4196 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5260 u22 22) u38 38),Z915,Z915⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5871 u53 53) u117 117) u127 127),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6886 u16 16),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4550 u38 38) u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5407 u50 50) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6184,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3441,(R Z7155 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z441,(R Z4791 u76 76),Z441,Z441⟩,⟨Z1378,(R Z5542 u93 93),Z1378,Z1378⟩,⟨Z2432,(R Z6412 u28 28),Z2432,Z2432⟩,⟨Z3689,(R (R Z7445 u16 16) u28 28),Z3689,Z3689⟩⟩,⟨⟨Z680,Z4944,Z680,Z680⟩,⟨Z1641,(R (R (R Z5742 u38 38) u50 50) u127 127),Z1641,Z1641⟩,⟨Z2825,Z6598,Z2825,Z2825⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R (R Z5312 u22 22) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1973 u118 118),Z5996,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6931,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4618 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5442 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),Z6248,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3506,(R Z7217 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z486,(R (R (R Z4820 u50 50) u76 76) u93 93),Z486,Z486⟩,⟨(R u84 Z1431 84),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2491 108),Z6460,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3741,(R Z7578 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4973 u50 50) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5777 u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6652 u99 99),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4388 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1014 84),Z5342,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2012 71),Z6048,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R Z7046 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4690 u50 50) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5479,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,(R Z6308 u16 16),Z2323,Z2323⟩,⟨Z3575,Z7284,Z3575,Z3575⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z4864 u53 53) u76 76) u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1553,Z5615,Z1553,Z1553⟩,⟨(R Z2556 u117 117),(R Z6508 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3833,(R Z7650 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u1 Z823 1),Z5027,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z5809,Z1743,Z1743⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4082⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4436,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5382,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z6112 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4737 u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5502 u127 127),Z1336,Z1336⟩,⟨(R u126 Z2394 126),Z6358,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3620,(R Z7398 u16 16),Z3620,Z3620⟩⟩,⟨⟨Z620,(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),Z620,Z620⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5709 u38 38),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2661,(R Z6548 u28 28),Z2661,Z2661⟩,⟨Z3883,(R (R Z7749 u28 28) u99 99),Z3883,Z3883⟩⟩,⟨⟨(R u84 Z891 84),(R Z5200 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1789 u36 36),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4212 u22 22) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4232 u22 22) u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5214 u22 22),Z899,Z899⟩,⟨(R u100 Z1857 100),(R (R (R Z5849 u53 53) u117 117) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z3033 57),(R Z6839 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z194,(R (R Z4454 u53 53) u117 117),Z194,Z194⟩,⟨Z1108,Z5390,Z1108,Z1108⟩,⟨(R u121 Z2115 121),Z6136,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7118 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R Z4749 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5513 u93 93),Z1358,Z1358⟩,⟨Z2407,Z6380,Z2407,Z2407⟩,⟨Z3642,(R Z7409 u16 16),Z3642,Z3642⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z4899 u53 53) u76 76) u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1606,(R (R Z5716 u38 38) u127 127),Z1606,Z1606⟩,⟨Z2666,(R Z6562 u28 28),Z2666,Z2666⟩,⟨Z3911,(R Z7760 u28 28),Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4284,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R Z5285 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z5968,Z1908,Z1908⟩,⟨Z3119,(R Z6891 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z291,Z4570,Z291,Z291⟩,⟨(R u7 Z1146 7),(R Z5422 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2177 108),(R Z6196 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3451,Z7183,Z3451,Z3451⟩⟩,⟨⟨Z455,(R Z4797 u76 76),Z455,Z455⟩,⟨Z1389,(R Z5551 u93 93),Z1389,Z1389⟩,⟨(R (R Z2453 u79 79) u127 127),Z6428,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3708,(R (R Z7452 u16 16) u28 28),Z3708,Z3708⟩⟩,⟨⟨Z692,Z4950,Z692,Z692⟩,⟨Z1649,Z5753,Z1649,Z1649⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6620,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4354 u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1003 84),(R Z5326 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3302 126),(R Z6940 u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4646 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5459 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u108 Z2274 108),Z6260,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3545,Z7243,Z3545,Z3545⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4832 u50 50) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1461,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1461,Z1461⟩,⟨(R u108 Z2499 108),Z6484,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3756,(R Z7592 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z799,Z4989,Z799,Z799⟩,⟨(R u65 Z1695 65),(R (R Z5792 u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2941 57),Z6668,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4054 u22 22)⟩⟩,⟨⟨⟨Z88,(R (R Z4399 u50 50) u93 93),Z88,Z88⟩,⟨(R u84 Z1019 84),(R (R Z5367 u38 38) u50 50),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2024 u99 99),(R Z6062 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3351,(R Z7071 u16 16),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z362 71),(R Z4706 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),(R (R Z5484 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2345,(R (R Z6322 u16 16) u99 99),Z2345,Z2345⟩,⟨Z3596,(R Z7302 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4871 u76 76),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1560,(R Z5626 u50 50),Z1560,Z1560⟩,⟨(R Z2612 u118 118),Z6524,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3860,(R Z7694 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1751 100),(R (R Z5819 u53 53) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4251 u22 22) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5856 u50 50) u127 127),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u121 Z3048 121),(R Z6845 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),(R Z5396 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z6162,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3427,(R (R Z7130 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4775 u22 22) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5519 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,Z6394,Z2418,Z2418⟩,⟨Z3649,(R (R Z7416 u16 16) u99 99),Z3649,Z3649⟩⟩,⟨⟨Z652,(R Z4927 u22 22),Z652,Z652⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5725 u38 38),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u84 Z2696 84),Z6572,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3967,(R Z7767 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4310 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z944 84),(R (R Z5298 u22 22) u50 50),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1922 u117 117),Z5978,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3199 126),Z6895,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z295,Z4590,Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5429 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z6212,Z2204,Z2204⟩,⟨Z3488,(R (R Z7192 u16 16) u28 28),Z3488,Z3488⟩⟩,⟨⟨Z462,(R Z4803 u76 76),Z462,Z462⟩,⟨Z1393,(R (R Z5558 u93 93) u127 127),Z1393,Z1393⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6442,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3716,(R Z7474 u16 16),Z3716,Z3716⟩⟩,⟨⟨Z700,Z4959,Z700,Z700⟩,⟨Z1653,(R (R Z5764 u53 53) u117 117),Z1653,Z1653⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6632 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4366 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1007 84),(R Z5331 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),Z6024,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z6968,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),Z4667,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1219 84),(R Z5467 u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6284,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3563,(R Z7252 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z499,(R (R (R Z4853 u38 38) u50 50) u76 76),Z499,Z499⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5598 u38 38),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),(R Z6494 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,(R Z7613 u99 99),Z3762,Z3762⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5013,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1712,Z5800,Z1712,Z1712⟩,⟨(R u121 Z2950 121),Z6684,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4059⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4407 u53 53) u93 93) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5374,Z1023,Z1023⟩,⟨(R u100 Z2061 100),Z6080,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3357,(R (R Z7075 u16 16) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4718 u53 53) u117 117) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u93 93),(R Z5493 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2382 126),(R Z6332 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3611,Z7342,Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z4878 u76 76),Z599,Z599⟩,⟨Z1565,(R Z5638 u50 50),Z1565,Z1565⟩,⟨Z2623,Z6532,Z2623,Z2623⟩,⟨Z3864,(R (R Z7734 u28 28) u99 99),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z853 65),(R Z5045 u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R (R Z5827 u50 50) u127 127),Z1755,Z1755⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6783 u16 16) u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4191 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4264,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z908,(R (R (R Z5234 u22 22) u93 93) u127 127),Z908,Z908⟩,⟨(R u100 (R Z1867 u99 99) 100),(R (R Z5864 u53 53) u117 117),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R Z3069 u127 127),(R Z6868 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4530 u38 38) u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5403 u50 50),Z1129,Z1129⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3433,(R Z7136 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z431 65),(R Z4784 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5535 u38 38) u93 93),Z1373,Z1373⟩,⟨Z2427,Z6406,Z2427,Z2427⟩,⟨Z3665,(R Z7435 u16 16),Z3665,Z3665⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4938 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,(R (R Z5738 u38 38) u50 50),Z1638,Z1638⟩,⟨(R u84 Z2707 84),Z6592,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R (R Z3984 u22 22) u76 76),Z7852,(R (R Z3984 u22 22) u76 76),(R (R Z3984 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨(R u126 Z3205 126),Z6900,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4602,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5437 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2219 108),Z6232,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3501,(R Z7200 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z483,(R (R Z4813 u76 76) u93 93),Z483,Z483⟩,⟨(R u84 Z1425 84),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2486 108),Z6450,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3733,(R Z7528 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z704,(R (R Z4968 u38 38) u93 93),Z704,Z704⟩,⟨Z1657,(R Z5773 u127 127),Z1657,Z1657⟩,⟨(R u56 Z2884 56),(R Z6646 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4382 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1011 84),(R Z5338 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1996 7),Z6036,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,(R Z7038 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z334,(R (R (R Z4679 u50 50) u53 53) u117 117),Z334,Z334⟩,⟨(R Z1232 u120 120),(R Z5475 u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6300 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3570,Z7267,Z3570,Z3570⟩⟩,⟨⟨Z515,(R Z4860 u76 76),Z515,Z515⟩,⟨(R u126 Z1544 126),(R Z5606 u38 38),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3823,Z7631,Z3823,Z3823⟩⟩,⟨⟨Z811,Z5019,Z811,Z811⟩,⟨(R u100 Z1739 100),(R Z5805 u50 50),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z4418 u93 93) u127 127),Z141,Z141⟩,⟨(R Z1049 u53 53),(R (R Z5378 u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2080 u120 120),Z6094,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3375,(R Z7080 u16 16),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4734 u22 22) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5498 u50 50) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2390 126),(R Z6346 u16 16),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3616,(R Z7382 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z612,(R (R Z4883 u50 50) u76 76),Z612,Z612⟩,⟨Z1577,(R (R Z5643 u53 53) u117 117),Z1577,Z1577⟩,⟨Z2652,(R (R Z6542 u28 28) u99 99),Z2652,Z2652⟩,⟨Z3880,(R Z7740 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z864,(R (R (R Z5053 u53 53) u117 117) u127 127),Z864,Z864⟩,⟨Z1779,(R (R (R Z5834 u53 53) u117 117) u127 127),Z1779,Z1779⟩,⟨(R u57 Z3019 57),(R Z6788 u16 16),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4199 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4278,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z917,Z917⟩,⟨(R Z1897 u53 53),Z5956,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6887,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4554,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1139 7),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3443,(R Z7156 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z444,(R Z4792 u76 76),Z444,Z444⟩,⟨Z1384,(R Z5543 u93 93),Z1384,Z1384⟩,⟨(R Z2449 u79 79),Z6416,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3690,(R (R (R Z7446 u16 16) u28 28) u99 99),Z3690,Z3690⟩⟩,⟨⟨Z683,Z4945,Z683,Z683⟩,⟨Z1642,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1642,Z1642⟩,⟨(R u56 Z2830 56),Z6600,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),(R Z5313 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u118 118),Z5998,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3231,(R Z6933 u16 16),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z316 7),(R Z4620 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5454 u38 38),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2269 108),Z6250,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3517,(R Z7220 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1433,(R (R Z5572 u50 50) u93 93),Z1433,Z1433⟩,⟨(R u108 Z2493 108),Z6464,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3752,(R Z7588 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5778 u50 50) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z6654,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R (R (R Z4034 u53 53) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4390 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1015 84),(R Z5346 u50 50),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2013 71),Z6052,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7053 u16 16),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4695 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5480 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,(R (R Z6310 u16 16) u28 28),Z2334,Z2334⟩,⟨Z3589,Z7285,Z3589,Z3589⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4866 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1554,(R Z5616 u127 127),Z1554,Z1554⟩,⟨(R Z2607 u118 118),Z6512,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3835,(R Z7651 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z825 1),(R Z5030 u50 50),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,(R Z5810 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2958 121),(R Z6733 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4084⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4440,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5383,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),Z6118,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,Z7098,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),(R Z4743 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R (R (R Z5505 u53 53) u117 117) u127 127),Z1337,Z1337⟩,⟨Z2401,Z6360,Z2401,Z2401⟩,⟨Z3632,(R (R Z7401 u16 16) u28 28),Z3632,Z3632⟩⟩,⟨⟨Z621,(R (R Z4892 u50 50) u76 76),Z621,Z621⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5711 u38 38) u50 50),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2662 u99 99),(R Z6550 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3885,(R (R Z7751 u28 28) u99 99),Z3885,Z3885⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5202 u22 22) u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1790 u36 36),(R Z5841 u50 50),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z3029 57),(R Z6811 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4214 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4240 u22 22) u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R (R Z5216 u22 22) u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5852 u127 127),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u57 Z3034 57),(R Z6840 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4455 u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1110,(R Z5391 u50 50),Z1110,Z1110⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,Z7125,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4750 u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,(R (R Z5515 u50 50) u93 93),Z1360,Z1360⟩,⟨Z2413,Z6382,Z2413,Z2413⟩,⟨Z3644,(R Z7412 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R (R Z4900 u53 53) u76 76) u117 117) u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5717 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z6564 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3915,(R Z7761 u28 28),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4290 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R Z5286 u22 22) u50 50),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1919,(R Z5972 u16 16),Z1919,Z1919⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6892,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4575 u53 53) u117 117),Z292,Z292⟩,⟨(R u7 Z1148 7),(R Z5423 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨Z3452,(R Z7188 u16 16),Z3452,Z3452⟩⟩,⟨⟨Z456,(R (R Z4798 u76 76) u127 127),Z456,Z456⟩,⟨Z1390,(R Z5552 u93 93),Z1390,Z1390⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3710,(R Z7463 u16 16),Z3710,Z3710⟩⟩,⟨⟨Z693,(R Z4951 u127 127),Z693,Z693⟩,⟨Z1650,(R Z5755 u50 50),Z1650,Z1650⟩,⟨(R (R Z2874 u117 117) u120 120),Z6622,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4355 u53 53) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),(R Z5327 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),Z6012,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),(R Z6941 u16 16),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4648 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6268 u99 99),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z493,(R (R (R Z4834 u53 53) u76 76) u117 117),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5580 u93 93) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2500,Z6486,Z2500,Z2500⟩,⟨Z3758,(R Z7594 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z800,(R Z4990 u127 127),Z800,Z800⟩,⟨(R u65 Z1703 65),Z5794,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4055 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4400 u50 50) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1020 84),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2030,(R Z6064 u28 28),Z2030,Z2030⟩,⟨Z3352,(R (R Z7072 u16 16) u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4714 u53 53) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),(R Z5487 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2346,(R (R Z6324 u16 16) u99 99),Z2346,Z2346⟩,⟨Z3608,(R Z7310 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4875 u76 76) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1562,(R (R Z5628 u53 53) u117 117),Z1562,Z1562⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,⟨Z3861,(R Z7695 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z847 65),(R Z5041 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),Z5821,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2963 121),(R Z6754 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4118 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4254,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),(R (R Z5227 u22 22) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u121 Z3058 121),(R Z6846 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5397 u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z6164,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R Z7132 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4777 u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5520 u93 93) u127 127),Z1369,Z1369⟩,⟨Z2420,Z6396,Z2420,Z2420⟩,⟨Z3651,(R Z7418 u16 16),Z3651,Z3651⟩⟩,⟨⟨Z657,(R Z4929 u22 22),Z657,Z657⟩,⟨Z1634,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1634,Z1634⟩,⟨(R u100 Z2700 100),(R Z6576 u99 99),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨(R Z3974 u76 76),(R Z7768 u28 28),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4311 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z945 84),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1923 u117 117),Z5980,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3200 126),Z6896,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z296,Z4591,Z296,Z296⟩,⟨(R u71 Z1163 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2207,Z6216,Z2207,Z2207⟩,⟨Z3489,(R Z7193 u16 16),Z3489,Z3489⟩⟩,⟨⟨Z472,(R (R Z4807 u50 50) u76 76),Z472,Z472⟩,⟨Z1421,(R Z5559 u93 93),Z1421,Z1421⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6444,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3719,(R Z7491 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z701,(R (R Z4962 u53 53) u117 117),Z701,Z701⟩,⟨Z1654,Z5766,Z1654,Z1654⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z6634 u99 99),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4368 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1008 84),(R Z5332 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6028,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z6996 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R Z4670 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),(R (R Z5469 u53 53) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6288,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3564,(R Z7254 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z500,(R (R Z4854 u38 38) u76 76),Z500,Z500⟩,⟨(R u126 Z1539 126),(R (R Z5602 u38 38) u50 50),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2522 57),(R Z6496 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3763,(R Z7615 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5015 u50 50),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5801 u127 127),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2951 121),Z6688,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4060⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u22 22),Z5375,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u100 Z2067 100),Z6082,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3359,(R Z7076 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R Z5494 u50 50),Z1288,Z1288⟩,⟨(R u126 Z2384 126),(R Z6340 u16 16),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3613,(R Z7359 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z602,(R (R (R Z4879 u53 53) u76 76) u117 117),Z602,Z602⟩,⟨Z1566,(R (R (R Z5639 u50 50) u53 53) u117 117),Z1566,Z1566⟩,⟨Z2629,(R Z6534 u28 28),Z2629,Z2629⟩,⟨Z3866,(R Z7736 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5046 u50 50) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R (R Z5828 u53 53) u117 117),Z1756,Z1756⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6784 u16 16),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4192 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4274,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R (R Z5243 u22 22) u53 53) u117 117),Z909,Z909⟩,⟨Z1871,(R (R (R Z5865 u53 53) u117 117) u127 127),Z1871,Z1871⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨Z247,(R (R (R Z4539 u38 38) u53 53) u117 117),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6174 u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3437,(R Z7138 u99 99),Z3437,Z3437⟩⟩,⟨⟨Z436,(R (R Z4785 u76 76) u93 93),Z436,Z436⟩,⟨Z1375,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1375,Z1375⟩,⟨Z2428,Z6408,Z2428,Z2428⟩,⟨Z3666,(R Z7439 u16 16),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4939,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1639,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1639,Z1639⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6594,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,(R Z3986 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4320,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R (R (R Z5308 u22 22) u53 53) u117 117),Z969,Z969⟩,⟨Z1963,(R Z5990 u28 28),Z1963,Z1963⟩,⟨(R u126 Z3206 126),Z6912,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4607 u53 53) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5439 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2222 108),(R Z6236 u16 16),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3503,(R Z7201 u16 16),Z3503,Z3503⟩⟩,⟨⟨Z484,(R (R Z4816 u76 76) u93 93),Z484,Z484⟩,⟨Z1427,(R Z5564 u93 93),Z1427,Z1427⟩,⟨(R u108 Z2487 108),Z6452,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3735,(R Z7530 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z716 7),(R Z4969 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,(R Z5774 u50 50),Z1658,Z1658⟩,⟨(R u56 Z2885 56),(R Z6648 u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4383 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1012 84),(R (R Z5339 u93 93) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),Z6040,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z7040,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5476,Z1235,Z1235⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6304 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3572,(R Z7273 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z519,(R (R Z4862 u50 50) u76 76),Z519,Z519⟩,⟨(R u126 Z1545 126),(R Z5611 u50 50),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z6504,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3824,(R Z7643 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1740 100),(R (R Z5806 u50 50) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2955 121),Z6710,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4072⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4420 u93 93) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1050,Z5380,Z1050,Z1050⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z386,(R Z4735 u76 76),Z386,Z386⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5499 u53 53) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2391 126),(R Z6348 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3618,Z7387,Z3618,Z3618⟩⟩,⟨⟨Z615,(R (R Z4888 u76 76) u127 127),Z615,Z615⟩,⟨Z1579,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1579,Z1579⟩,⟨Z2657,(R (R Z6544 u28 28) u99 99),Z2657,Z2657⟩,⟨Z3881,(R Z7746 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5197 u22 22) u38 38),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1787 u36 36),(R Z5837 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z3020 57),(R Z6790 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4200 u22 22) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4279,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5268 u22 22),Z932,Z932⟩,⟨Z1898,Z5958,Z1898,Z1898⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6888,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4555,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u7 Z1141 7),(R Z5417 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),Z6190,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3445,(R Z7157 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z452,(R (R Z4793 u50 50) u76 76),Z452,Z452⟩,⟨Z1385,(R (R Z5545 u50 50) u93 93),Z1385,Z1385⟩,⟨(R (R Z2450 u79 79) u127 127),Z6418,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3691,(R (R Z7448 u16 16) u28 28),Z3691,Z3691⟩⟩,⟨⟨Z689,(R Z4946 u50 50),Z689,Z689⟩,⟨Z1643,(R (R Z5746 u38 38) u127 127),Z1643,Z1643⟩,⟨(R u56 Z2832 56),(R Z6602 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4342,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1000 84),Z5314,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1975 u118 118),(R Z6002 u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6936 u16 16) u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4623,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,(R Z5455 u38 38),Z1177,Z1177⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6252,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3519,Z7222,Z3519,Z3519⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4825 u76 76) u93 93) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1435 84),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2495,(R Z6468 u99 99),Z2495,Z2495⟩,⟨Z3753,(R Z7589 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z723 7),(R Z4980 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z5779 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6656,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4391 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1016 84),Z5350,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2018 71),Z6056,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z7058 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4696 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),Z5481,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2336,(R (R Z6312 u16 16) u28 28),Z2336,Z2336⟩,⟨Z3591,Z7290,Z3591,Z3591⟩⟩,⟨⟨(R Z543 u76 76),(R Z4868 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1556,(R Z5619 u50 50),Z1556,Z1556⟩,⟨(R Z2608 u118 118),Z6514,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3854,Z7687,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5032 u53 53) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,(R (R (R Z5813 u53 53) u117 117) u127 127),Z1746,Z1746⟩,⟨(R u121 Z2959 121),(R Z6738 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4086⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4444,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5384 u50 50),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z7100 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4745 u50 50) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1339,(R Z5508 u127 127),Z1339,Z1339⟩,⟨Z2402,(R Z6362 u28 28),Z2402,Z2402⟩,⟨Z3633,(R Z7403 u16 16),Z3633,Z3633⟩⟩,⟨⟨Z623,(R (R (R Z4893 u50 50) u76 76) u127 127),Z623,Z623⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5712 u38 38),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2663 u99 99),(R Z6552 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3886,(R (R Z7752 u28 28) u99 99),Z3886,Z3886⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,(R (R Z5842 u50 50) u127 127),Z1791,Z1791⟩,⟨(R u57 Z3030 57),Z6815,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4216 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4246 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u121 Z3046 121),(R (R Z6841 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4456 u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨(R u121 Z2119 121),(R Z6142 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3424,(R Z7128 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4768 u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5516 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,Z6384,Z2415,Z2415⟩,⟨Z3645,(R (R Z7413 u16 16) u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4921 u22 22),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5719 u38 38) u50 50),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2694,(R Z6566 u28 28),Z2694,Z2694⟩,⟨Z3935,(R Z7762 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4294,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u117 117),Z5974,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3195 126),Z6893,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z293,Z4582,Z293,Z293⟩,⟨(R u7 Z1149 7),(R (R Z5425 u50 50) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨Z3454,(R Z7189 u16 16),Z3454,Z3454⟩⟩,⟨⟨Z459,(R (R Z4799 u76 76) u93 93),Z459,Z459⟩,⟨Z1391,(R (R Z5553 u50 50) u93 93),Z1391,Z1391⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6432,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3713,(R (R Z7469 u16 16) u99 99),Z3713,Z3713⟩⟩,⟨⟨Z695,Z4953,Z695,Z695⟩,⟨Z1651,(R Z5760 u127 127),Z1651,Z1651⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6624,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1005 84),(R (R Z5329 u38 38) u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3306 126),(R Z6961 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4658 u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,Z5465,Z1210,Z1210⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6272,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z496,(R (R Z4837 u76 76) u127 127),Z496,Z496⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2504,Z6488,Z2504,Z2504⟩,⟨Z3759,(R Z7595 u28 28),Z3759,Z3759⟩⟩,⟨⟨Z804,(R Z5010 u38 38),Z804,Z804⟩,⟨(R u65 Z1704 65),(R Z5795 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6680,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4056 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4402 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5371 u38 38),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6068,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3353,(R Z7073 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4715 u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5488 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6328 u16 16),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3609,(R Z7322 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4876 u76 76),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1563,(R Z5631 u127 127),Z1563,Z1563⟩,⟨Z2619,Z6528,Z2619,Z2619⟩,⟨Z3862,(R Z7696 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z849 65),(R Z5042 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1753 100),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2964 121),Z6761,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4256,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1863 100),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z3059 121),(R Z6847 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4468 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5401,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z7134 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5532 u38 38) u93 93),Z1370,Z1370⟩,⟨Z2423,Z6400,Z2423,Z2423⟩,⟨Z3661,(R Z7420 u16 16),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4931 u22 22) u50 50),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1635,(R Z5730 u38 38),Z1635,Z1635⟩,⟨(R u84 Z2701 84),Z6580,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z3976 u76 76),(R Z7830 u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4312 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5301 u22 22) u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,Z5984,Z1951,Z1951⟩,⟨(R u126 Z3202 126),Z6898,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4594,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),Z5433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u44 44),Z6224,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3498,(R (R Z7195 u16 16) u99 99),Z3498,Z3498⟩⟩,⟨⟨Z473,(R (R (R Z4809 u53 53) u76 76) u117 117),Z473,Z473⟩,⟨(R u84 Z1422 84),(R (R Z5560 u50 50) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6446,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3722,(R Z7502 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z702,(R Z4965 u127 127),Z702,Z702⟩,⟨Z1655,(R Z5767 u127 127),Z1655,Z1655⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6636 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4372 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1009 84),(R (R Z5334 u50 50) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1993 7),Z6030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z6998 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4674 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5472 u127 127),Z1222,Z1222⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3566,(R Z7255 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z503,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z503,Z503⟩,⟨(R u126 Z1541 126),(R Z5603 u38 38),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),Z6498,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3764,Z7624,Z3764,Z3764⟩⟩,⟨⟨(R Z808 u79 79),Z5016,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R Z5802 u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R u121 Z2952 121),Z6702,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4062⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4414 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5376 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u100 Z2069 100),Z6084,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3372,(R Z7077 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5495 u50 50) u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2386 126),(R Z6342 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3614,(R Z7360 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z606,(R Z4881 u76 76),Z606,Z606⟩,⟨Z1571,(R Z5641 u50 50),Z1571,Z1571⟩,⟨Z2632,(R Z6536 u28 28),Z2632,Z2632⟩,⟨Z3868,(R Z7738 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5047 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,(R Z5831 u127 127),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6785 u16 16),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4194 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4275,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R (R Z5259 u22 22) u38 38),Z910,Z910⟩,⟨(R Z1893 u38 38),(R Z5868 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6885,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4546 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1135 7),(R Z5406 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6176 u16 16),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3439,(R Z7153 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z440,(R Z4786 u76 76),Z440,Z440⟩,⟨Z1376,(R (R Z5540 u38 38) u93 93),Z1376,Z1376⟩,⟨Z2429,(R Z6410 u28 28),Z2429,Z2429⟩,⟨Z3668,(R (R Z7444 u16 16) u28 28),Z3668,Z3668⟩⟩,⟨⟨Z679,(R Z4941 u38 38),Z679,Z679⟩,⟨Z1640,(R (R Z5741 u38 38) u50 50),Z1640,Z1640⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6596,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4326 u38 38),Z35,Z35⟩,⟨(R u84 Z997 84),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1971 u118 118),(R Z5992 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3209 126),Z6926,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4614,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5441,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2225 108),Z6244,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3505,(R Z7205 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z485,(R (R Z4818 u76 76) u93 93),Z485,Z485⟩,⟨(R u84 Z1429 84),(R (R Z5565 u93 93) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,(R Z6456 u28 28),Z2489,Z2489⟩,⟨Z3737,(R Z7568 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z719 7),(R Z4970 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1659,Z1659⟩,⟨(R u56 Z2888 56),(R Z6650 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4386 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R Z5341 u38 38),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2007 71),(R Z6044 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3324,(R Z7043 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z337 7),(R Z4686 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5477 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6306 u16 16),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z7275 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z535,(R Z4863 u76 76),Z535,Z535⟩,⟨(R u126 Z1546 126),(R (R Z5613 u53 53) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R Z6506 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,(R Z7649 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z817 1),(R Z5023 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),(R (R Z5807 u53 53) u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2956 121),Z6712,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4434,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1072 u117 117),(R Z5381 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),(R Z6110 u16 16),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,Z7092,Z3382,Z3382⟩⟩,⟨⟨Z387,(R Z4736 u76 76),Z387,Z387⟩,⟨Z1328,Z5501,Z1328,Z1328⟩,⟨(R u126 Z2393 126),Z6352,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3619,Z7396,Z3619,Z3619⟩⟩,⟨⟨Z618,(R (R Z4889 u50 50) u76 76),Z618,Z618⟩,⟨Z1584,(R Z5652 u127 127),Z1584,Z1584⟩,⟨(R Z2660 u99 99),(R Z6546 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3882,(R Z7747 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5198 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1788 u36 36),(R Z5838 u50 50),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z3021 57),(R Z6791 u16 16),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4280,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R (R Z5273 u22 22) u53 53) u117 117),Z935,Z935⟩,⟨Z1899,Z5962,Z1899,Z1899⟩,⟨(R u108 Z3107 108),Z6889,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z287,Z4559,Z287,Z287⟩,⟨(R u7 Z1143 7),(R Z5418 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2166 108),Z6192,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3446,Z7170,Z3446,Z3446⟩⟩,⟨⟨Z453,(R Z4794 u76 76),Z453,Z453⟩,⟨Z1387,(R Z5549 u93 93),Z1387,Z1387⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6422 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3696,(R (R Z7450 u16 16) u28 28),Z3696,Z3696⟩⟩,⟨⟨Z690,Z4947,Z690,Z690⟩,⟨Z1644,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1644,Z1644⟩,⟨(R Z2851 u53 53),(R Z6604 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4346 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),Z5317,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1976 u118 118),(R Z6004 u99 99),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6937 u16 16),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4636 u53 53) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5456 u38 38),Z1182,Z1182⟩,⟨(R u108 Z2271 108),(R Z6254 u28 28),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4827 u38 38) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1438 84),(R (R Z5575 u50 50) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2497 108),Z6472,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3754,(R (R Z7590 u28 28) u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z725 7),Z4981,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5785 u53 53) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2897 56),Z6664,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4046 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4392 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),(R Z5351 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),Z6058,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z7069 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z344 7),Z4702,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),(R Z5482 u50 50),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2342,(R Z6314 u16 16),Z2342,Z2342⟩,⟨Z3593,(R Z7298 u16 16),Z3593,Z3593⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4869 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1557,(R (R Z5621 u53 53) u117 117),Z1557,Z1557⟩,⟨Z2610,Z6516,Z2610,Z2610⟩,⟨Z3858,(R Z7688 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z840 65),(R Z5036 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1749 100),(R Z5816 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2960 121),Z6745,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4102⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4450,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1103,Z5388,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z6130 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,Z7104,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z4746 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,(R (R Z5510 u38 38) u93 93),Z1340,Z1340⟩,⟨Z2404,Z6368,Z2404,Z2404⟩,⟨Z3635,(R (R Z7404 u16 16) u99 99),Z3635,Z3635⟩⟩,⟨⟨Z625,(R (R (R Z4894 u53 53) u76 76) u117 117),Z625,Z625⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5713 u38 38) u53 53) u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2664 u99 99),(R Z6558 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z3895 u76 76),(R (R Z7753 u28 28) u99 99),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨Z895,(R (R Z5208 u22 22) u93 93),Z895,Z895⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5843 u53 53) u117 117),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u57 Z3031 57),Z6817,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4218 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32753 ok32753)
