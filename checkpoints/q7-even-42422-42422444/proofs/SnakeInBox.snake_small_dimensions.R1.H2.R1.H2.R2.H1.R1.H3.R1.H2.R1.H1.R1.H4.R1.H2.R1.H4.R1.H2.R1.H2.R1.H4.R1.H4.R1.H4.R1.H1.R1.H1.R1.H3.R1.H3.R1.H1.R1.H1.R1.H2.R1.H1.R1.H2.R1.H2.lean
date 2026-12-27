import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 1130534363252768862) (lf 57349)) (node (lf 6644097059) (lf 1080981565829988363) (lf 6644097059) (lf 6644097059)) (node (lf 14161633475) (lf 1116991671688069172) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1080992560946430028) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13490004101) (lf 3424627) (lf 93467883945996) (lf 13490004101)) (node (lf 58827831877675) (lf 1116976278525132824) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 8043744286519220420662) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411994831) (lf 1130480481410842632) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 765696603746287642) (lf 1812111379)) (node (lf 62126769446929) (lf 8043591158634331406380) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 1053962166686400570) (lf 5704933445) (lf 5704933445)) (node (lf 16577781975) (lf 1130491477466808342) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 109960223162440) (lf 130854635290686) (lf 10268893333)) (node (lf 2039991) (lf 8265123224305089069100) (lf 2039991) (lf 2039991)) (node (lf 794715) (lf 109956800544840) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 1130534359494672422) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335429) (lf 3457353) (lf 693629114103578632) (lf 1335429)) (node (lf 55528357404677) (lf 1053968763756265483) (lf 55528357404677) (lf 55528357404677)) (node (lf 109964384813188) (lf 8486511179185817124916) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726941351) (lf 1026943867054456916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797121270128132100) (lf 3408255) (lf 7010438369321756573716) (lf 9887797121270128132100)) (node (lf 24741897609229) (lf 8633977029991542095896) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 8855464076158700388406) (lf 7449862223) (lf 7449862223)) (node (lf 132507191877809) (lf 137997836664840) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801122323) (lf 900819990092513334) (lf 1071944679627096096) (lf 46732801122323)) (node (lf 132503030833297) (lf 900814488306401324) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151126) (lf 7896107289032050409536) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105581) (lf 1130493676758532122) (lf 2105581) (lf 2105581))) (node (node (lf 119857170497674) (lf 119856096297036) (lf 14898937944) (lf 119857170497674)) (node (lf 1414162721943142426) (lf 9150638997438796218412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 1117002666804412488) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 1130517867491098672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 882780299661443080) (lf 4630585349)) (node (lf 15369412773) (lf 8043555118842196099096) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 8855419057754612645974) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187979) (lf 83571944095768) (lf 9932685332) (lf 1187979)) (node (lf 8707709976289488486540) (lf 1035911484024717336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750363153) (lf 1053947873035026490) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056437) (lf 1130494775330652172) (lf 2056437) (lf 2056437))) (node (node (lf 47830836387863) (lf 109960223064122) (lf 999890383050162214) (lf 47830836387863)) (node (lf 12282405043) (lf 9150449846254446313516) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882121) (lf 1008911876090396736) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 1130496975696117792) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228128799) (lf 136348770959436) (lf 4228128799) (lf 4228128799)) (node (lf 4228341815) (lf 98961147248692) (lf 4228341815) (lf 4228341815)) (node (lf 6510288929) (lf 9150666034429723279432) (lf 6510288929) (lf 6510288929)) (node (lf 3309863) (lf 1130534361105285182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 6125012663782550487052) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 8043600154838469885976) (lf 12282355879) (lf 12282355879)) (node (lf 58829040083011) (lf 963870381587398710) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 8855473103149164445786) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473609) (lf 819749693805658119) (lf 855766397270605846) (lf 3288473609)) (node (lf 12819243183) (lf 8634103130781108699160) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 131948912148538) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1103469879568367636) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 900825487650652224) (lf 96762929397808) (lf 1253401)) (node (lf 1499191) (lf 1080958476085723180) (lf 1499191) (lf 1499191)) (node (lf 6376087635) (lf 8855419045659984740416) (lf 6376087635) (lf 6376087635)) (node (lf 3514795) (lf 1130507971080994852) (lf 3514795) (lf 3514795))) (node (node (lf 10805780625) (lf 128649974677515) (lf 10805780625) (lf 10805780625)) (node (lf 12953575613) (lf 8855301945472603127860) (lf 12953575613) (lf 12953575613)) (node (lf 6913024067) (lf 1026940568519524428) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 138002265997386) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 7010429355525432049672) (lf 286727)) (node (lf 12013838499) (lf 1080983764853276679) (lf 12013838499) (lf 12013838499)) (node (lf 55530236715075) (lf 1026919677798547508) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099004218327990436) (lf 1008923970718318676) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1138699) (lf 3375481) (lf 7453340366678639755276) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 7896071238244798824472) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448837) (lf 9150548930943806783542) (lf 5436448837) (lf 5436448837)) (node (lf 8855513644349823500462) (lf 1130488177992351752) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422773267) (lf 98961147199499) (lf 10335485978) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 819749694074175532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 1080987063388209210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 1130500273559961622) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 1026930675263766600) (lf 936856480538820676) (lf 88520954912905)) (node (lf 1482905) (lf 8855419034664868462636) (lf 1482905) (lf 1482905)) (node (lf 794701) (lf 1026930672914759752) (lf 794701) (lf 794701)) (node (lf 3178773) (lf 1130511270018580522) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3342667) (lf 8191075019440519381000) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1080992560946429959) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125357748953220) (lf 864791188308705334) (lf 125357748953220) (lf 125357748953220)) (node (lf 135255434215590) (lf 1117015860944044116) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 139275) (lf 3539327) (lf 8781325800401094754324) (lf 139275)) (node (lf 1351104630041640972) (lf 963853888912982040) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 9150620988537844842550) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 134699301928968) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182836929063844724740) (lf 100064618512438) (lf 93469494558756) (lf 10182836929063844724740)) (node (lf 132504104607889) (lf 1035922479140782124) (lf 132504104607889) (lf 132504104607889)) (node (lf 122060220809366) (lf 9150485886046581620800) (lf 122060220809366) (lf 122060220809366)) (node (lf 1941693) (lf 1130507970409906202) (lf 1941693) (lf 1941693))) (node (node (lf 10403094669) (lf 125353386082380) (lf 10403094669) (lf 10403094669)) (node (lf 1548469) (lf 7379517383576880857140) (lf 1548469) (lf 1548469)) (node (lf 123160269373654) (lf 8634040106774604464200) (lf 123160269373654) (lf 123160269373654)) (node (lf 3178785) (lf 16845766704) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3227993) (lf 999873890375745544) (lf 4630683653)) (node (lf 125905692565637) (lf 8633850929201975492632) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 8043645207327418089526) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444022773874507946) (lf 9150611998930776129622) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 6272586621870053474326) (lf 1433739)) (node (lf 3288719403) (lf 8265105198911463276568) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573321) (lf 109956800512058) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056439) (lf 1130500272888872972) (lf 2056439) (lf 2056439))) (node (node (lf 84023517438318590189256710) (lf 5637619723) (lf 1071947978161979430) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 8043681230626878980140) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 1080969471202066496) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 1130514567882424352) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 117657073008724) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 1053941275965210676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 125351037141068) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 138001863344196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 319495) (lf 3441003) (lf 7453178237092054122508) (lf 319495)) (node (lf 11879637157) (lf 8855256894083166552088) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 1035927976699068470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 8634112177562782056544) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 8781505945485701529622) (lf 5436219409)) (node (lf 16040452267) (lf 8855473066865280729112) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 123151745450042) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 1130496974890811412) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 105558753935371) (lf 11811881008) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 1008900880974118956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586587) (lf 8855446067257749012544) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 16845668388) (lf 3211529) (lf 3211529))) (node (node (lf 15100813457) (lf 131948912214027) (lf 15100813457) (lf 15100813457)) (node (lf 12953460897) (lf 8265042163909842763828) (lf 12953460897) (lf 12953460897)) (node (lf 15369789603) (lf 1117012562409111628) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 1130534361910591562) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 81372987424776) (lf 548875)) (node (lf 12013887651) (lf 1117015860944044039) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 1116991671688134708) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 1080981565829988436) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 614411) (lf 3473785) (lf 999876089399001100) (lf 614411)) (node (lf 783720904639398026) (lf 8486367048604578218008) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 8634058111277509328950) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 1130494775062216712) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 963869285364187188) (lf 792721501253402656) (lf 12013707411)) (node (lf 12953460911) (lf 819749695819005996) (lf 12953460911) (lf 12953460911)) (node (lf 52232775721043) (lf 1117018059967332410) (lf 52232775721043) (lf 52232775721043)) (node (lf 25233924184) (lf 1130517865746268182) (lf 25233924184) (lf 25233924184))) (node (node (lf 720660063086346376) (lf 1117002667811340360) (lf 114355115524166) (lf 720660063086346376)) (node (lf 16711688345) (lf 9150593961442522431532) (lf 16711688345) (lf 16711688345)) (node (lf 6510338139) (lf 1117002666804346952) (lf 6510338139) (lf 6510338139)) (node (lf 3162391) (lf 138000118513706) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3342673) (lf 7453250292487068925960) (lf 1597579)) (node (lf 15369281699) (lf 1117024658312331376) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 963870381587251254) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 1117018059967332436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647185) (lf 819738704125280280) (lf 7453250299084138692628) (lf 647185)) (node (lf 95119232770189) (lf 1035911484024651800) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 900825483422728250) (lf 1712209) (lf 1712209)) (node (lf 1153054011597390000) (lf 16845438984) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10268876933) (lf 1008906378532012039) (lf 104464611000356) (lf 10268876933)) (node (lf 3959857203) (lf 7379562415175108132908) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951382) (lf 1008911876090331200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640652350) (lf 1130517866014703642) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12684894349) (lf 128649974611979) (lf 12684894349) (lf 12684894349)) (node (lf 35738356244527) (lf 8043600170231632674868) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 8486511190180933402696) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 138001460543550) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 999873890375893000) (lf 11074084997)) (node (lf 56628540137507) (lf 810731500911099928) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473106039078920) (lf 8633941017687197483062) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16175177957) (lf 9150639020528540401750) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 1053925882802143239) (lf 87970996813846) (lf 1695919)) (node (lf 3154468903) (lf 8855401009271242670104) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1117002666804314170) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 1130517865075179532) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 123151745236999) (lf 855777393594843178) (lf 100615582834835)) (node (lf 169328347856932) (lf 9150485875051465343020) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526426865689) (lf 8486466149786613104704) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 16442982432) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 123151745449995) (lf 1318945) (lf 1318945)) (node (lf 105565935550638) (lf 864790089602433076) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589668512) (lf 136347495596108) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440941) (lf 138002668585030) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1368199) (lf 3309935) (lf 7010501415318493364236) (lf 1368199)) (node (lf 1368201) (lf 83568521330712) (lf 1368201) (lf 1368201)) (node (lf 129206509461699) (lf 963870381587464246) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449960495) (lf 8855473108646722584676) (lf 7449960495) (lf 7449960495))) (node (node (lf 14026940557) (lf 981879282806915079) (lf 909809594007109654) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 9150666008041444212760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102157552558725185994768402) (lf 131948912214074) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974935) (lf 1130514567077117972) (lf 974935) (lf 974935))) (node (node (lf 48930482233365) (lf 963875882702389312) (lf 104459510792254) (lf 48930482233365)) (node (lf 12819292311) (lf 1080958476085788716) (lf 12819292311) (lf 12819292311)) (node (lf 122610245066955) (lf 8855464081656258527296) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 1130507971215212582) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453030032) (lf 981902375571374166) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5033730115) (lf 98961684267060) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1080987063388209228) (lf 15772442819) (lf 15772442819)) (node (lf 3473719) (lf 16846028880) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 675614715594063880) (lf 77978150488493595035746308)) (node (lf 55528357404707) (lf 1080989262411497479) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926090784102505085681668) (lf 8265123228703135580212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219110) (lf 1035947767908483156) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 3219847) (lf 8781559983183671934988) (lf 1663115)) (node (lf 1053937981793255562) (lf 900803493458673688) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6375989323) (lf 8855446061760190873654) (lf 6375989323) (lf 6375989323)) (node (lf 1657386792661942320) (lf 1130507969201946632) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161240211) (lf 1116991672963498036) (lf 909815091565248544) (lf 14161240211)) (node (lf 11879686289) (lf 8633895976193365557292) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470535) (lf 1117021358502264890) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105595) (lf 16442900502) (lf 2105595) (lf 2105595))) (node (node (lf 10404368998033136959498) (lf 9328820300) (lf 15972810822) (lf 10404368998033136959498)) (node (lf 34638576050203) (lf 8634112148975479734316) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 1026930672914825288) (lf 6376087631) (lf 6376087631)) (node (lf 3293463) (lf 1130534359763107882) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 8191210127429340741640) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 7379472332187444281368) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 1035927976698921014) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 1080992560946430036) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385055) (lf 83567984181255) (lf 855765298966937620) (lf 385055)) (node (lf 130303739076749) (lf 963853888913047576) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 981890277923356730) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 1130488178260787212) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1080963973643681799) (lf 93469628776486) (lf 1237015)) (node (lf 3691405347) (lf 8412580083304722071596) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603545) (lf 1080969471202000960) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249018081) (lf 16845586458) (lf 17249018081) (lf 17249018081))) (node (node (lf 103364428988556) (lf 131948912148491) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362592311) (lf 8855256909476329340980) (lf 4362592311) (lf 4362592311)) (node (lf 53332690018385) (lf 9150611991234194735176) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 1130525565012131902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 6124994649384040972300) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 7379517368183718068248) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13960290440) (lf 900819986669961270) (lf 13960290440) (lf 13960290440)) (node (lf 1957999) (lf 8486529214475047567450) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1116976278524854279) (lf 765694405930991638) (lf 2214731789)) (node (lf 7449468967) (lf 8486511163792654336024) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322158224) (lf 123151745384506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859763) (lf 16845471756) (lf 1859763) (lf 1859763))) (node (node (lf 963853893275631750) (lf 128649974464523) (lf 909820589123387434) (lf 963853893275631750)) (node (lf 12148170917) (lf 1008900880974053420) (lf 12148170917) (lf 12148170917)) (node (lf 66526426767385) (lf 8265123235300205346880) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326211) (lf 1103475378200330276) (lf 3326211) (lf 3326211))) (node (node (lf 10625612834976808763408) (lf 125351037141003) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 1053959967663112268) (lf 6913040483) (lf 6913040483)) (node (lf 3244337) (lf 2007110) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 7010528436916257636364) (lf 9740205138888510980100)) (node (lf 1450121) (lf 1026904284635545624) (lf 1450121) (lf 1450121)) (node (lf 1053955576127045770) (lf 1035927976699134006) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090855) (lf 8855491124144743727206) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14027071633) (lf 1026915282369413164) (lf 1071939182068957206) (lf 14027071633)) (node (lf 62126769446959) (lf 7379508371979579588652) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 1080981565829988410) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 16845537300) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330573011789929414664) (lf 109956263641095) (lf 114361960628286) (lf 10330573011789929414664)) (node (lf 1581239) (lf 8412679162496524402732) (lf 1581239) (lf 1581239)) (node (lf 1126021967331868874) (lf 9150620994035402981440) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 137999850078246) (lf 3293453) (lf 3293453))) (node (node (lf 3422855203) (lf 1026938369496236043) (lf 3422855203) (lf 3422855203)) (node (lf 5570650179) (lf 1026919677798481972) (lf 5570650179) (lf 5570650179)) (node (lf 195719848542244) (lf 1117018059967332428) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440955) (lf 2056280) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3309887) (lf 16443621486) (lf 155653)) (node (lf 3422904355) (lf 1117010364392734806) (lf 3422904355) (lf 3422904355)) (node (lf 15235375299) (lf 963869282075836468) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1117021358502264908) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 13490069641) (lf 3473779) (lf 7010555458514021908492) (lf 13490069641)) (node (lf 58827831861283) (lf 7379562404179991855128) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448843) (lf 8412679167994082541622) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994799) (lf 1130484879457419272) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5570207763) (lf 900818890580885556) (lf 7453250302382673575962) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 8412526040109193527340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933397) (lf 1080983764853276730) (lf 5704933397) (lf 5704933397)) (node (lf 16577781943) (lf 1130493676490096662) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 109956800512011) (lf 936856480001867844) (lf 88520954929289)) (node (lf 16711606425) (lf 8412697176895033917484) (lf 16711606425) (lf 16711606425)) (node (lf 745557) (lf 963880277192048712) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 1103478677137915946) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597573) (lf 3539273) (lf 7010483398720960593928) (lf 1597573)) (node (lf 55528894275589) (lf 1080990361923141639) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 9150593965840568942644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135255904018658) (lf 1035951066443415636) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 11611021453) (lf 3441023) (lf 7453160227091591118868) (lf 11611021453)) (node (lf 26941055082509) (lf 8855337958876459368472) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 9150611981338590085174) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 1130514566271811592) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 29138736029701) (lf 100064618446902) (lf 130852622024736) (lf 29138736029701)) (node (lf 12953460881) (lf 94563100737580) (lf 12953460881) (lf 12953460881)) (node (lf 103367511405016791359471638) (lf 8043681241621995257920) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2105533) (lf 1130494776270176282) (lf 2105533) (lf 2105533))) (node (node (lf 10805797013) (lf 123151745384455) (lf 15972810840) (lf 10805797013)) (node (lf 12953559213) (lf 9150666019036560490540) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195727) (lf 8043744296414825070664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 138000521166896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 107761266884616) (lf 1409392645)) (node (lf 15369281669) (lf 8264916047727113371672) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 864791189114060854) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498218) (lf 8412724221582542372950) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1187975) (lf 83568521052171) (lf 909808494495481876) (lf 1187975)) (node (lf 8707709974640019669132) (lf 1053925882802634776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1080969471201902650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 1103475376589717516) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 5100748807) (lf 11140644902) (lf 47832447000599)) (node (lf 12148170915) (lf 900814488574951468) (lf 12148170915) (lf 12148170915)) (node (lf 48934106505241) (lf 1026926274868314176) (lf 48934106505241) (lf 48934106505241)) (node (lf 1157561459784024256) (lf 1130500274231050272) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 6375612447) (lf 117653516222471) (lf 6375612447) (lf 6375612447)) (node (lf 4228341807) (lf 98961684119604) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 117653516222540) (lf 6510223393) (lf 6510223393)) (node (lf 3326247) (lf 134703328313412) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3424615) (lf 6272586616372495335436) (lf 1105927)) (node (lf 15503581351) (lf 8264961083723387158552) (lf 15503581351) (lf 15503581351)) (node (lf 58829979623499) (lf 981884780365316150) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 8855491117547673960538) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957257) (lf 94561892663303) (lf 855766398478565398) (lf 5435957257)) (node (lf 16040468655) (lf 8855464059666025971736) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 136347495530554) (lf 5839167571) (lf 5839167571)) (node (lf 2007221) (lf 1130491477332590612) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768341) (lf 105562176585792) (lf 11811733552) (lf 18143619768341)) (node (lf 30239992635415) (lf 1116987273641558060) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087627) (lf 9150566950839874437184) (lf 6376087627) (lf 6376087627)) (node (lf 3547567) (lf 1130514568150859812) (lf 3547567) (lf 3547567))) (node (node (lf 12953329817) (lf 128652189450324) (lf 12953329817) (lf 12953329817)) (node (lf 12953575601) (lf 900818886621462580) (lf 12953575601) (lf 12953575601)) (node (lf 15504023779) (lf 1035947767908483148) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 1130525565817438282) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3440961) (lf 7231790284410349322248) (lf 548871)) (node (lf 15235063971) (lf 1080983766665396314) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1035926877187506228) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074083391570215076) (lf 1026938369496236116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 3408249) (lf 104463000387596) (lf 106507)) (node (lf 96218878664867) (lf 8043645190834743672856) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436448781) (lf 8265123229802647207990) (lf 5436448781) (lf 5436448781)) (node (lf 1080995317913600174) (lf 1103469878763061256) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5570256915) (lf 98961684070407) (lf 747685504979615776) (lf 5570256915)) (node (lf 11216124835161333678096) (lf 7084369473998944649260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704818709) (lf 1117015860944044090) (lf 5704818709) (lf 5704818709)) (node (lf 206716307161176) (lf 1130507970141470742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805780629) (lf 1035937874518523976) (lf 114362363281476) (lf 10805780629)) (node (lf 2039989) (lf 8412724198492798189612) (lf 2039989) (lf 2039989)) (node (lf 696397) (lf 1035937872303718472) (lf 696397) (lf 696397)) (node (lf 3195157) (lf 138000118366250) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597575) (lf 3178833) (lf 87970057289736) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 1080992560946429963) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 900819985864540214) (lf 56630687899719) (lf 56630687899719)) (node (lf 135255904018598) (lf 1035953265466703956) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 139271) (lf 117656804573195) (lf 693635712381304852) (lf 139271)) (node (lf 97318390292645) (lf 981868287690899480) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 8855491097756464660534) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367919390896) (lf 137997836812296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981044251920580612) (lf 100061195714571) (lf 7010555471708161441828) (lf 10182981044251920580612)) (node (lf 8855301943827497320592) (lf 1053936877918699564) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 105558754033728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058959936815292) (lf 1130511268944838682) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12684845205) (lf 125351037075467) (lf 12684845205) (lf 12684845205)) (node (lf 1548461) (lf 819754093328646196) (lf 1548461) (lf 1548461)) (node (lf 123160269373646) (lf 8855401035659521736776) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211553) (lf 1103512762401538096) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 9127378952) (lf 4630814725)) (node (lf 125906229436549) (lf 8855211858086892765208) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 8265006136212335362102) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 8634112172065223917654) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695883) (lf 1026904284635267079) (lf 7010483406417541988374) (lf 1695883)) (node (lf 3288719399) (lf 8412679151501408124952) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595529) (lf 981894675969933370) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023651) (lf 1130507969470382092) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 117653516009483) (lf 122056931524646) (lf 84023517546404981246148614)) (node (lf 819754100241744018) (lf 8265042159511796252716) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332287332377) (lf 1116998268757901376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 1130517866417356832) (lf 3219847) (lf 3219847))) (node (node (lf 4228112407) (lf 119856096297044) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 1080962874132086836) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345375905) (lf 126450682986572) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260715) (lf 16443277380) (lf 3260715) (lf 3260715)))) (node (node (node (lf 581639) (lf 3457387) (lf 693631314334793740) (lf 581639)) (node (lf 1368229) (lf 9150404799263056248856) (lf 1368229) (lf 1368229)) (node (lf 99740291233317385855918090) (lf 1053942375476985910) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 8855473106447699329120) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 94563637493767) (lf 882787996242837526) (lf 9731940489)) (node (lf 12819226791) (lf 9150620972045170425880) (lf 12819226791) (lf 12819226791)) (node (lf 5839151171) (lf 125351037141050) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 1130500273425743892) (lf 8121147479) (lf 8121147479))) (node (node (lf 48930482233367) (lf 105562445086784) (lf 1071953475720118320) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 1026915279752036396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107521051) (lf 9150593972437638709312) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 1130534359360454692) (lf 3227913) (lf 3227913))) (node (node (lf 15101075617) (lf 136347495596039) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595480224) (lf 8412616116499787612212) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15772475619) (lf 1026943867054456908) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 138002668650576) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 6493929528659879837704) (lf 286739)) (node (lf 15235113123) (lf 1117015861950873696) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8265105214304626065460) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1117010363385823316) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1155211) (lf 3506553) (lf 7674755338759085572108) (lf 1155211)) (node (lf 8633859947400709554314) (lf 8633941001194523066392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 8855419040162426601526) (lf 6376005711) (lf 6376005711)) (node (lf 62129856716849) (lf 1130496974085505032) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1026919677798285319) (lf 855771896036704288) (lf 14161191059)) (node (lf 16174686383) (lf 8043600165833586163756) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 1053968763756265530) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754200477940) (lf 134700241453078) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1269787) (lf 5637767175) (lf 13959299142) (lf 1269787)) (node (lf 2039961) (lf 8634103141776224976940) (lf 2039961) (lf 2039961)) (node (lf 6510338135) (lf 963880277192114248) (lf 6510338135) (lf 6510338135)) (node (lf 3211543) (lf 1130525563669954602) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3277139) (lf 7010555456314998652936) (lf 1335443)) (node (lf 99517413499043) (lf 6715389545532692463640) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 981884780365168694) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 1053968763756265556) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253963) (lf 83566776221707) (lf 765693306419363860) (lf 253963)) (node (lf 130303739125925) (lf 1053925882802569240) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 105558217064506) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 1130534357481406472) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 1026920777309929479) (lf 11006427172) (lf 12147957909)) (node (lf 3557187619) (lf 864785691555921964) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 1026926274868248640) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640521278) (lf 137999044771866) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87971266199692) (lf 128652189450316) (lf 87971266199692) (lf 87971266199692)) (node (lf 35738356244511) (lf 8412535051706494795828) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510338137) (lf 8634085142770878251080) (lf 6510338137) (lf 6510338137)) (node (lf 3227941) (lf 1130514569895690302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 9127526408) (lf 13221568645)) (node (lf 56628540203047) (lf 810731501447970840) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 8855301946572114755638) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 9150666042126304673878) (lf 16175177901) (lf 16175177901))) (node (node (lf 927837190414745734) (lf 1053925882802143243) (lf 747680007421476886) (lf 927837190414745734)) (node (lf 4228243499) (lf 9150548914451132366872) (lf 4228243499) (lf 4228243499)) (node (lf 132505178546321) (lf 5637767226) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056403) (lf 137998105247756) (lf 2056403) (lf 2056403))) (node (node (lf 118209782161559) (lf 123151745237003) (lf 104465013653546) (lf 118209782161559)) (node (lf 169328347856916) (lf 94563637755948) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526963769417) (lf 8634040102376557953088) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 16845635616) (lf 3285391) (lf 3285391))) (node (node (lf 35736342749209) (lf 123154631229524) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819284142) (lf 864790090139303988) (lf 12819284142) (lf 12819284142)) (node (lf 1153045214564843680) (lf 1008923970718318668) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457325) (lf 16442392646) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122313) (lf 3375473) (lf 90169349013516) (lf 1122313)) (node (lf 1450149) (lf 963853888912834584) (lf 1450149) (lf 1450149)) (node (lf 129207314800843) (lf 981884780365381686) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927759) (lf 8855491123045232099428) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715081) (lf 1008900880973791239) (lf 114359276273686) (lf 10805715081)) (node (lf 1450033) (lf 6715425585324827770924) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 136347495596090) (lf 14698602707) (lf 14698602707)) (node (lf 974903) (lf 1130517865612050452) (lf 974903) (lf 974903))) (node (node (lf 48929945329673) (lf 1026926277485690944) (lf 999903577189695550) (lf 48929945329673)) (node (lf 105015642742935) (lf 1116987273641623596) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 9150611986836148224064) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 137999849930790) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 1008923973335646294) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 963869282075770932) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 1117015860944044108) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 1130534362313244752) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 675614716802023432) (lf 1106053)) (node (lf 55528894275619) (lf 1080989262411497483) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 8412697181293080428596) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238163494748198) (lf 1053962166686400596) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9395961868) (lf 9887652990688889487364)) (node (lf 1417261) (lf 900803493995544600) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 9150593966940080570422) (lf 7449731147) (lf 7449731147)) (node (lf 202317723467824) (lf 1103489669972656136) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7748434236364146507923) (lf 100064618299446) (lf 936836689329520672) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8855256905078282829868) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470487) (lf 1117024657037197370) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056429) (lf 16845553686) (lf 2056429) (lf 2056429))) (node (node (lf 10404369013426501148682) (lf 117656804573260) (lf 13556711498) (lf 10404369013426501148682)) (node (lf 1414164371814629418) (lf 8855473077860397006892) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376054863) (lf 1035937872303784008) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 1130507971886301232) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3539285) (lf 104462731952136) (lf 872488965)) (node (lf 11611185285) (lf 774702703892070424) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 1053942375476838454) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962059) (lf 1117021358502264916) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 83571944030232) (lf 882786895523250196) (lf 647199)) (node (lf 6936768500368374268044) (lf 981868287690965016) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 1008911876090232890) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 1130491476795719692) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1080963973643681803) (lf 855775194571587622) (lf 30238247673875)) (node (lf 3691405331) (lf 8486367059599694495788) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348809) (lf 1116998268757835840) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018049) (lf 1130534358689366042) (lf 17249018049) (lf 17249018049))) (node (node (lf 103364831641740) (lf 136347495530503) (lf 103364831641740) (lf 103364831641740)) (node (lf 4362592303) (lf 9150404814656219037748) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018337) (lf 8634112164368642523208) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211559) (lf 16443228222) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 6272568601973985820684) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 819738700165857304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699776136) (lf 8265042165009354391606) (lf 114362699776136) (lf 114362699776136)) (node (lf 62129856929895) (lf 8634103167064992415834) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 792716003695263766) (lf 3288473613)) (node (lf 7449600047) (lf 8855446045267516456984) (lf 7449600047) (lf 7449600047)) (node (lf 1080978823360086160) (lf 125351037075514) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1728691) (lf 1130534357749841932) (lf 1728691) (lf 1728691))) (node (node (lf 7896026202252887867526) (lf 131948912001031) (lf 11409227818) (lf 7896026202252887867526)) (node (lf 12148170901) (lf 1026915279751970860) (lf 12148170901) (lf 12148170901)) (node (lf 103972048137830297584173128) (lf 8412697187890150195264) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3350935) (lf 1130496975964553252) (lf 3350935) (lf 3350935))) (node (node (lf 10625756950164884619280) (lf 126450682986503) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926223028256) (lf 8412580087702768582708) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 1080981565829988428) (lf 7181475939) (lf 7181475939)) (node (lf 3260721) (lf 2056262) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 765688907164893196) (lf 9740205143286557491204)) (node (lf 96768164659336) (lf 1035911484024504344) (lf 96768164659336) (lf 96768164659336)) (node (lf 1053962173398212746) (lf 1053942375477051446) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090831) (lf 9150639029324633423974) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027202705) (lf 1053936877918584843) (lf 122055857782806) (lf 14027202705)) (node (lf 35737416605713) (lf 810742496027377708) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 1008926169741606970) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 1130534358286712852) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573015638421454856) (lf 109960223096904) (lf 999903577189843006) (lf 10330573015638421454856)) (node (lf 12953510041) (lf 8634040091381441675308) (lf 12953510041) (lf 12953510041)) (node (lf 1126021967331868826) (lf 8855491103254022799424) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 1130525563401519142) (lf 3326221) (lf 3326221))) (node (node (lf 6644080675) (lf 1035945568885194763) (lf 6644080675) (lf 6644080675)) (node (lf 13624713411) (lf 1035926877187440692) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1053968763756265548) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473723) (lf 138004682096728) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 16846274670) (lf 286725)) (node (lf 11208532131) (lf 1035947770123173978) (lf 11208532131) (lf 11208532131)) (node (lf 1017928978064244931) (lf 981883680853753908) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1099008066820260036) (lf 1117024657037197388) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 13490135177) (lf 3539315) (lf 7453277316283856453644) (lf 13490135177)) (node (lf 90067113590792198824411146) (lf 864774696439644184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 8486466144289054965814) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913796814) (lf 1103464381204840456) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1812127763) (lf 98961147199495) (lf 765696604954247194) (lf 1812127763)) (node (lf 11216124835161333678124) (lf 8855247897879028072492) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5973385285) (lf 1026943867054456890) (lf 5973385285) (lf 5973385285)) (node (lf 16577650871) (lf 1130494776001740822) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780631) (lf 963880280480464968) (lf 107758045675588) (lf 10805780631)) (node (lf 1581237) (lf 8486484153190006341676) (lf 1581237) (lf 1581237)) (node (lf 745549) (lf 981894675969966152) (lf 745549) (lf 745549)) (node (lf 3293455) (lf 1130500274902138922) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1138823) (lf 3195211) (lf 720650711867850760) (lf 1138823)) (node (lf 10773132750418740527108) (lf 1080990361923141643) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 8855464075059188760628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846502) (lf 1053965465221333076) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11610988677) (lf 3473791) (lf 675621313871790100) (lf 11610988677)) (node (lf 1351106279510458404) (lf 9150485864056349065240) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 8634112154473037873206) (lf 14966989007) (lf 14966989007)) (node (lf 141303419117745) (lf 1103496267042521096) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46732801155093) (lf 100060658843659) (lf 91270471270436) (lf 46732801155093)) (node (lf 16174817457) (lf 94563637608492) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068439) (lf 8265042170506912530496) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007277) (lf 1130496975293464602) (lf 2007277) (lf 2007277))) (node (node (lf 10805797005) (lf 123154362794060) (lf 130856782774366) (lf 10805797005)) (node (lf 1581245) (lf 819754092120686644) (lf 1581245) (lf 1581245)) (node (lf 123710025162959) (lf 8265105225299742343240) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 1130525564072607792) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3178841) (lf 936823494653034504) (lf 2483134469)) (node (lf 99517413499013) (lf 8412490000317058220056) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 864791189650931766) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 9150593984532266614870) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1433745) (lf 83572212531224) (lf 9932832788) (lf 1433745)) (node (lf 8707709976289488437388) (lf 1080947480969510936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 1116998268757737530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1130496974353940492) (lf 2007251) (lf 2007251))) (node (node (lf 47832447049751) (lf 5100748811) (lf 999890383050309670) (lf 47832447049751)) (node (lf 12148170899) (lf 900814489111822380) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 1035933474257272896) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162371) (lf 1130507970812559392) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 117656804573268) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 981883680853540916) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 119852807913548) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 138001863196740) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73735) (lf 3457383) (lf 7231817308207136849932) (lf 73735)) (node (lf 15503646887) (lf 8412535036313332006936) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 1008906378532192310) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 8486529217773582450784) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288604689) (lf 94567328596012) (lf 8191210135125922136086) (lf 3288604689)) (node (lf 11745452199) (lf 9150611964845915668504) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 117653516222522) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1130493676355878932) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 105558753935367) (lf 1071953475719970864) (lf 13745439023113)) (node (lf 34638307581975) (lf 963864884029325356) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 8412724209487914467392) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 1130525563267301412) (lf 3383707) (lf 3383707))) (node (node (lf 15100813465) (lf 131948912214023) (lf 15100813465) (lf 15100813465)) (node (lf 12953575585) (lf 900818887158333492) (lf 12953575585) (lf 12953575585)) (node (lf 15772459235) (lf 1053962166686400588) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 16443326538) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 666607516339306504) (lf 155659)) (node (lf 11476983971) (lf 1026943867054456839) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 1053941275965423668) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099008066820014244) (lf 1035945568885194836) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 221195) (lf 3424633) (lf 909804095509413900) (lf 221195)) (node (lf 129204361732267) (lf 8265006119719660945432) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 8412697182392592056374) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 1130491476527284232) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 98965106884660) (lf 91270202834976) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 7379517379178834346028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12544182333624451366932) (lf 1053967664244621370) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25233924214) (lf 137998776188950) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268876937) (lf 1053952273028038728) (lf 8781587035567761784900) (lf 10268876937)) (node (lf 1581209) (lf 8634085127377715462188) (lf 1581209) (lf 1581209)) (node (lf 1826911) (lf 1053952271081635912) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 1130514568553513002) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3211601) (lf 747672310840082440) (lf 1204363)) (node (lf 11611185315) (lf 1117021359777448042) (lf 11611185315) (lf 11611185315)) (node (lf 56630687948871) (lf 100060658876470) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720846502) (lf 1053967664244621396) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 774702701744422923) (lf 720657310145576980) (lf 253969)) (node (lf 97318390292621) (lf 1008889885857775640) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 9150639002936354357302) (lf 16040845519) (lf 16040845519)) (node (lf 9445818464107209818288) (lf 1130525561388253192) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268876947) (lf 100064886947894) (lf 96768029491236) (lf 10268876947)) (node (lf 1466419) (lf 1080958476085575724) (lf 1466419) (lf 1466419)) (node (lf 135254360342678) (lf 963875879145537600) (lf 135254360342678) (lf 135254360342678)) (node (lf 7449862207) (lf 137999044624410) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805747853) (lf 126452897726540) (lf 10805747853) (lf 10805747853)) (node (lf 1564735) (lf 819754093865517108) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 9150548940839411433544) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244321) (lf 1130534360165761072) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 936823495189987336) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 9150359763266782461976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039095364) (lf 8412580088802280210486) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 9150621006130030886998) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433735) (lf 1026904284635267083) (lf 720658409657204758) (lf 1433735)) (node (lf 4228259887) (lf 8486466127796380549144) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 1008916274136809530) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 137998105100300) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 119855827861562) (lf 7010555475006696325162) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 8486403088396713525292) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 8265105220901695832128) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 134700912541728) (lf 3227907) (lf 3227907))) (node (node (lf 6375596055) (lf 123151745449991) (lf 6375596055) (lf 6375596055)) (node (lf 12886466742) (lf 1116991671687921716) (lf 12886466742) (lf 12886466742)) (node (lf 140752589668560) (lf 128649974677580) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309867) (lf 16845930564) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3244399) (lf 8781343810401557757964) (lf 1122439)) (node (lf 11208532105) (lf 864774695634288664) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 1080963973643862070) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 8855491120846208843872) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 94567060373548) (lf 82469278236694) (lf 10805715085)) (node (lf 16040452263) (lf 8855491081263790243864) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 126450682986554) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 1130507970007253012) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346057) (lf 963875882433953856) (lf 882809986475393086) (lf 48929945346057)) (node (lf 11437512780695877238806) (lf 1035922479140995116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 8486529200181396406336) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 1130496976098770982) (lf 3260681) (lf 3260681))) (node (node (lf 123705863905425) (lf 136348502523988) (lf 123705863905425) (lf 123705863905425)) (node (lf 1597507) (lf 8486403092794760036404) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1035951066443415628) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 1130525566220091472) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 7010438362724686807048) (lf 548883)) (node (lf 8338730055520019054755) (lf 1117015860944044043) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8412679166894570913844) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1008926169741606996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3539321) (lf 909804096448970764) (lf 1269899)) (node (lf 1053937981860438154) (lf 8855301930079440338968) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713616) (lf 1130500272620437512) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403111059) (lf 1080962875676033076) (lf 87966836375584) (lf 10403111059)) (node (lf 132504104607919) (lf 8412535047308448284716) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 1080990361923141690) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056427) (lf 137998776336406) (lf 2056427) (lf 2056427))) (node (node (lf 50031738740763) (lf 9060384844) (lf 720966) (lf 50031738740763)) (node (lf 1116998272919437464) (lf 8855464070661142249516) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6510338127) (lf 981894675970031688) (lf 6510338127) (lf 6510338127)) (node (lf 3227927) (lf 16443064362) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3342675) (lf 792708307113869320) (lf 1597587)) (node (lf 125905692565667) (lf 774702702684110872) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 1008906378532044854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 1080990361923141716) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385035) (lf 864774695634010123) (lf 7010555462912068419604) (lf 385035)) (node (lf 130303739125901) (lf 1080947480969445400) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 105558753935418) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 1130484879725854732) (lf 974899) (lf 974899))) (node (node (lf 12147925125) (lf 1026920777309929483) (lf 11006574628) (lf 12147925125)) (node (lf 3557187603) (lf 864785692092792876) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 1035933474257207360) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014103650366) (lf 1130525562596212762) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 103364831690900) (lf 131948912148487) (lf 103364831690900) (lf 103364831690900)) (node (lf 4362592315) (lf 8486322028001467220020) (lf 4362592315) (lf 4362592315)) (node (lf 6510338129) (lf 8855446071655795523656) (lf 6510338129) (lf 6510338129)) (node (lf 3260709) (lf 1130517868430622782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 1071931485487562760) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 819738698957897752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13960290500) (lf 9150449851752004452406) (lf 13960290500) (lf 13960290500)) (node (lf 15906676909) (lf 8412724223781565628506) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 1080947482513244184) (lf 8191102048734865047574) (lf 1187857)) (node (lf 7449468971) (lf 8634058094784834912280) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 117653516156986) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056371) (lf 1130525561656688652) (lf 2056371) (lf 2056371))) (node (node (lf 118209782145171) (lf 125351036928007) (lf 8781505956480817807402) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 963864884029259820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287234073) (lf 8855401031261475225664) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 1130534359092019232) (lf 3293443) (lf 3293443))) (node (node (lf 35736342700049) (lf 125351037140999) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 140752589553824) (lf 1026938369496236108) (lf 140752589553824) (lf 140752589553824)) (node (lf 3178801) (lf 16845045830) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 7453232280287582666764) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 981868287690752024) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 1008906378532257846) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449927727) (lf 9150639028225121796196) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940553) (lf 1008900880973791243) (lf 999881586957287446) (lf 14026940553)) (node (lf 35737416622125) (lf 810742494819418156) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134467) (lf 981902372551442490) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 1130525562193559572) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 1035933474257108999) (lf 12751257662) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 8043744281021662281772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 8634112159970596012096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1130514568285077542) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 1008923970718318603) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 981883680853688372) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1035953265466703948) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 138003608223832) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 8191029983444245594120) (lf 1138821)) (node (lf 29140078338053) (lf 1117018060974129252) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907571875973) (lf 8486484157588052852788) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012120989734) (lf 1080983764853276756) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 8781650055176219508748) (lf 9887797105876965343236)) (node (lf 26941055131685) (lf 7896107267041817853976) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 8486529194683838267446) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 1130511267736879112) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 864791188308672519) (lf 999887084515426336) (lf 1220629)) (node (lf 106114751766673) (lf 9150404810258172526636) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 900825483691229248) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056381) (lf 1130534358420930582) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 117653516156939) (lf 13959364688) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 9150620983040286703660) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376054815) (lf 1053952271081701448) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 138000521019440) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3359063) (lf 882780298453483528) (lf 1409359877)) (node (lf 15369347237) (lf 774702704428941336) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 1080963973643714614) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962027) (lf 1117024657037197396) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 83572212465688) (lf 882786896731209748) (lf 647215)) (node (lf 8707709976289488486564) (lf 1008889885857841176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 1026926274868150330) (lf 62127843418129) (lf 62127843418129)) (node (lf 1666396739890462770) (lf 1103472078054785036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47830433718291) (lf 1116992772206690358) (lf 8191210143922015158310) (lf 47830433718291)) (node (lf 3959840803) (lf 8633941012189639344172) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 963875879145603136) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952545) (lf 1130493677161185312) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214846491) (lf 136348502523980) (lf 2214846491) (lf 2214846491)) (node (lf 4362592287) (lf 864790088797077556) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 8855473093253559795784) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 16845881406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3539301) (lf 675616914617319436) (lf 13221666949)) (node (lf 12282290339) (lf 819738700702728216) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8855464095949909688410) (lf 7584211051) (lf 7584211051))) (node (node (lf 5435957261) (lf 1116976278524854283) (lf 96767089967126) (lf 5435957261)) (node (lf 11879702699) (lf 9150593950447406153752) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 126450682921018) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056518695862450) (lf 1103464382010146836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386017198214) (lf 131948912001035) (lf 855780692129726512) (lf 963870386017198214)) (node (lf 12148056213) (lf 1035922479140929580) (lf 12148056213) (lf 12148056213)) (node (lf 103971162662587912732344344) (lf 8486484164185122619456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3449251) (lf 1103478676735262756) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 126452897726548) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1441187619047604256) (lf 8486367063997741006900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 1117010363385823308) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 138004682096710) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143287027277830) (lf 3359091) (lf 7453250294686092181516) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1053925882802421784) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 1080963973643927606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090799) (lf 9150666050922397696102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 1053936880133685292) (lf 130851950936086) (lf 1204243)) (node (lf 62126769446957) (lf 810742496564248620) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 1026940568519524410) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 1130488178931875862) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954929301) (lf 109956263641099) (lf 12751405118) (lf 88520954929301)) (node (lf 16711688375) (lf 8855401020266358947884) (lf 16711688375) (lf 16711688375)) (node (lf 1126021967331803290) (lf 9150639008433912496192) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 16443031590) (lf 3162383) (lf 3162383))) (node (node (lf 2886000675) (lf 1053959967663112203) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1053941275965358132) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 1080990361923141708) (lf 195719848296484) (lf 195719848296484)) (node (lf 3522875) (lf 16443490398) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548869) (lf 3375425) (lf 630578719320277000) (lf 548869)) (node (lf 11476967587) (lf 1053962168901124186) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1008905279020630068) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 981902372551442516) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7379382255801213173892) (lf 3252619) (lf 96766418878476) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 864774696976515096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167996997) (lf 8855401025763917086774) (lf 5167996997) (lf 5167996997)) (node (lf 1080995317913796782) (lf 1130485978969063432) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570224147) (lf 98965106819124) (lf 8781415875692177211418) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 9150395803058917769260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973385237) (lf 1053965465221333050) (lf 5973385237) (lf 5973385237)) (node (lf 1117028512710705334) (lf 1130496975025029142) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10268893321) (lf 1008916276754251848) (lf 13153910852) (lf 10268893321)) (node (lf 12953493657) (lf 8634058105779951190060) (lf 12953493657) (lf 12953493657)) (node (lf 794709) (lf 1008916274136842312) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 1130507971483648042) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3260747) (lf 720650713075810312) (lf 1204359)) (node (lf 10773348927599370608674) (lf 1117019160485757030) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125357547602052) (lf 8855473082258443518004) (lf 125357547602052) (lf 125357547602052)) (node (lf 130857387704486) (lf 1080987063388209236) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 774698310208405636) (lf 3506559) (lf 82473304375316) (lf 774698310208405636)) (node (lf 1351106279510458380) (lf 83568521478168) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 8855473083357955145782) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837136) (lf 1130517864806744072) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801122309) (lf 100061195714567) (lf 7010528450110397169700) (lf 46732801122309)) (node (lf 16174686353) (lf 981879282807029804) (lf 16174686353) (lf 16174686353)) (node (lf 135254830145746) (lf 8412616123096857378880) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007229) (lf 1130500273828397082) (lf 2007229) (lf 2007229))) (node (node (lf 12684894363) (lf 123151745384459) (lf 12684894363) (lf 12684894363)) (node (lf 12685058221) (lf 7084369478396991160372) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099727) (lf 8412679177889687191624) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293467) (lf 16443113520) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 74772696842248) (lf 2483200005)) (node (lf 125906229502117) (lf 8486276976612030644248) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 7896071254737473241142) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224435015574619766954) (lf 8855464093750886432854) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695889) (lf 963853892201398296) (lf 1071938082557329428) (lf 1695889)) (node (lf 1433647) (lf 1116976278525345816) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 109956263641146) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 1103478675124649996) (lf 2007219) (lf 2007219))) (node (node (lf 84022336846697872777953286) (lf 5637619719) (lf 11140792358) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 7896107278036934131756) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1053947873035190336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 137999447277600) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 117653516222475) (lf 4228112411) (lf 4228112411)) (node (lf 4228309023) (lf 1026919677798334516) (lf 4228309023) (lf 4228309023)) (node (lf 123710025113761) (lf 123151745450060) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 134703328460868) (lf 3195179) (lf 3195179)))) (node (node (node (lf 188423) (lf 3391851) (lf 693631313126834188) (lf 188423)) (node (lf 8486322024707295297670) (lf 8633895965198249279512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979607107) (lf 1026920777310109750) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210991) (lf 8634103170363527299168) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 900814488306286599) (lf 104463671476246) (lf 5436088337)) (node (lf 12819226795) (lf 8634112137980363456536) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 119852807913530) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 1130494775867523092) (lf 991351) (lf 991351))) (node (node (lf 48929945346069) (lf 105562176651328) (lf 936845485422542896) (lf 48929945346069)) (node (lf 65424633159703) (lf 981879282807242796) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107586635) (lf 8486511185782886891584) (lf 6107586635) (lf 6107586635)) (node (lf 3178761) (lf 16443015204) (lf 3178761) (lf 3178761))) (node (node (lf 12953329809) (lf 131950455947348) (lf 12953329809) (lf 12953329809)) (node (lf 12953559201) (lf 8043681235024925491252) (lf 12953559201) (lf 12953559201)) (node (lf 15369789635) (lf 1080983764853276748) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 16845979722) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 666607517547266056) (lf 286731)) (node (lf 12013854883) (lf 1026943867054456843) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1080962874132299828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1053959967663112276) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3449251) (lf 76971720097804) (lf 352267)) (node (lf 129204227498147) (lf 8412580072309605793816) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 8486484158687564480566) (lf 5436465227) (lf 5436465227)) (node (lf 1076488969238724782) (lf 1130493675550572552) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 98961684070411) (lf 7453250305681208459296) (lf 10403094675)) (node (lf 11879702701) (lf 819749695282135084) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1080989262411497530) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 1130514567211335702) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805780617) (lf 1080973870792310856) (lf 13154058308) (lf 10805780617)) (node (lf 2040001) (lf 8855446056262632734764) (lf 2040001) (lf 2040001)) (node (lf 53332690034775) (lf 1080973869248512072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 1130517867088445482) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8191102041038283653128) (lf 1335435)) (node (lf 12148056227) (lf 1117024658043895920) (lf 12148056227) (lf 12148056227)) (node (lf 98530627489893313900199942) (lf 100061195747382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 1080989262411497556) (lf 1925227) (lf 1925227))) (node (node (lf 385041) (lf 810731504870522904) (lf 87970862596116) (lf 385041)) (node (lf 130304007577771) (lf 1026904284635693080) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978771065200842) (lf 9150666024534118629430) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1153054011731607728) (lf 16442785800) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12147925139) (lf 963870384875814966) (lf 855774095059959844) (lf 12147925139)) (node (lf 3691421747) (lf 1116987273641410604) (lf 3691421747) (lf 3691421747)) (node (lf 135254830145686) (lf 981890277923455040) (lf 135254830145686) (lf 135254830145686)) (node (lf 210014640652382) (lf 1130514567479771162) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12684894357) (lf 126450682920971) (lf 12684894357) (lf 12684894357)) (node (lf 35738356244535) (lf 7896026217641687826484) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177982670) (lf 8412724213885960978504) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 1130511271360757822) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 114358336749576) (lf 10000343173)) (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095304) (lf 8486367065097252634678) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726061) (lf 8855491115348650704982) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695879) (lf 1035911486507892760) (lf 8191075027137100775446) (lf 1695879)) (node (lf 7449485359) (lf 8634040080386325397528) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353737) (lf 1035937872303685690) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023603) (lf 1130514566540247052) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 119856096297018) (lf 96768432144426) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 8855337969871575646252) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972287513) (lf 8412679173491640680512) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 1130525562998865952) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 123154362794068) (lf 6375858207) (lf 6375858207)) (node (lf 12886466734) (lf 7379562419573154644020) (lf 12886466734) (lf 12886466734)) (node (lf 123709957996704) (lf 131948912214092) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391789) (lf 138002265882694) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3285391) (lf 7453205258689818394636) (lf 1237127)) (node (lf 1450151) (lf 83567984459800) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 1116992771199696950) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449960527) (lf 9150666047623862812768) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 963864887317676076) (lf 10066903062) (lf 11879456909)) (node (lf 16040583343) (lf 9150638986443679940632) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 128649974677562) (lf 6107586627) (lf 6107586627)) (node (lf 974951) (lf 137998641971220) (lf 974951) (lf 974951))) (node (node (lf 18143619751945) (lf 963875879145439243) (lf 107764890763326) (lf 18143619751945)) (node (lf 12819292327) (lf 1053936877918912556) (lf 12819292327) (lf 12819292327)) (node (lf 52232909840411) (lf 8634103152771341254720) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1130500274633703462) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 136347495596043) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 9150485879449511854132) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1053965465221333068) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 16443375696) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 7231799291609604079624) (lf 548899)) (node (lf 1351717) (lf 1035953265466703879) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 8855401024664405458996) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012121219142) (lf 1026940568519524436) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1400971) (lf 3187075) (lf 8191264172823892541452) (lf 1400971)) (node (lf 1053936882281627786) (lf 9150449835259330035736) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302214727) (lf 8634085132875273601078) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 1103486371437723656) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 10737991712) (lf 12013756563)) (node (lf 12953460909) (lf 8486322023603420708908) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 1080992560946430010) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 1130525562327777302) (lf 2056411) (lf 2056411))) (node (node (lf 10404224882845061103626) (lf 5637767179) (lf 14898937926) (lf 10404224882845061103626)) (node (lf 34638576115755) (lf 9150611975841031946284) (lf 34638576115755) (lf 34638576115755)) (node (lf 6376087639) (lf 1008916274136907848) (lf 6376087639) (lf 6376087639)) (node (lf 3277079) (lf 16845717546) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3391829) (lf 855758701897170952) (lf 1597603)) (node (lf 125906229436579) (lf 7084324427007554584600) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1026920777309962294) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1117019159478976596) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647179) (lf 900803497418096664) (lf 7231979442191768993812) (lf 647179)) (node (lf 103915460010125) (lf 1116976278525280280) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 963875879145439290) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 1130485979237498892) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 1035927976698888199) (lf 130852890460196) (lf 810731505810817156)) (node (lf 3959873587) (lf 8043645201829859950636) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1053947873035124800) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018097) (lf 16442933274) (lf 17249018097) (lf 17249018097))) (node (node (lf 103364831690892) (lf 131950455947340) (lf 103364831690892) (lf 103364831690892)) (node (lf 35738356211743) (lf 8633895980591412068404) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338081) (lf 9150593976835685220424) (lf 6510338081) (lf 6510338081)) (node (lf 3309861) (lf 138001460691006) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 130851011411976) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490487432) (lf 900819986133090358) (lf 13490487432) (lf 13490487432)) (node (lf 1080994218402152620) (lf 8634085152666482901082) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140957193) (lf 1080947480969019403) (lf 91269531746326) (lf 1140957193)) (node (lf 4228243495) (lf 8412724187497681911832) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670280) (lf 119852807847994) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1859795) (lf 16442818572) (lf 1859795) (lf 1859795))) (node (node (lf 819738705199775878) (lf 128649974464519) (lf 7453367404769078444074) (lf 819738705199775878)) (node (lf 169328347742228) (lf 981879282807177260) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526963769369) (lf 9150548936441364922432) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 1130494776941264932) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293657) (lf 125353386082388) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1035945568885194828) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 138003608223814) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 8191102043237306908684) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 1008889885857628184) (lf 1351817) (lf 1351817)) (node (lf 981897982089117834) (lf 1026920777310175286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110620845065368920025317422) (lf 9150666049822886068324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879587985) (lf 1026915279751708679) (lf 10067050518) (lf 11879587985)) (node (lf 62125695688749) (lf 7084360466799689891884) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1026938369496236090) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 16442884116) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573015638421454868) (lf 1053947875249963072) (lf 111063425695806) (lf 10330573015638421454868)) (node (lf 1499317) (lf 8265105209906579554348) (lf 1499317) (lf 1499317)) (node (lf 120410684874907) (lf 8855473088855513284672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 1130517866820010022) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 1008923973604081750) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 1008905279020564532) (lf 5570617411) (lf 5570617411)) (node (lf 195719848542276) (lf 1080989262411497548) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391803) (lf 2007128) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 82472499068936) (lf 1204357)) (node (lf 55528894341157) (lf 1117018061242564708) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357748953282) (lf 8855419039062914973748) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407143526567) (lf 1117012562409111636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 6272568606372032331796) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 8634103147273783115830) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 134699301781512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29138736029715) (lf 864791188308672523) (lf 10738139168) (lf 29138736029715)) (node (lf 132504104607917) (lf 864785690750566444) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151174) (lf 900825484228100160) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105589) (lf 1130491477735243802) (lf 2105589) (lf 2105589))) (node (node (lf 14698111123) (lf 119852807847943) (lf 130855843250256) (lf 14698111123)) (node (lf 1414164371814563866) (lf 8855491092258906521644) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105784551419033653416149022) (lf 1080973869248577608) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162395) (lf 1130514568956166192) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483101701) (lf 3408215) (lf 7674728314962298044424) (lf 2483101701)) (node (lf 12148056197) (lf 7895981166252251250712) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 1116992771199549494) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 8412697199984778100822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 83568521052167) (lf 81369766608916) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 1026904284635758616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 1035933474257109050) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 1130493675819008012) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 105557411708935) (lf 104464745218086) (lf 30238650343447)) (node (lf 3959840787) (lf 8855301941074556616748) (lf 3959840787) (lf 3959840787)) (node (lf 53332287348761) (lf 981890277923520576) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952513) (lf 1130494776672829472) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214846487) (lf 136347495530507) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 900818886352912436) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510288977) (lf 8855491107652069310536) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 1103512763341062206) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 8781325796003048243212) (lf 13221798021)) (node (lf 15503515811) (lf 7896026202248525037592) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 100061195894838) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929871) (lf 8634112174264247173210) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731785) (lf 810742499986800684) (lf 8781442895090918227990) (lf 2214731785)) (node (lf 11879702695) (lf 8486529178191163850776) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898621072) (lf 128649974612026) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2040053) (lf 1130485979774369812) (lf 2040053) (lf 2040053))) (node (node (lf 963870385950048390) (lf 136348770959418) (lf 104465416306736) (lf 963870385950048390)) (node (lf 9002857884217955877012) (lf 1053936877918847020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 8634058116775067467840) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 1130500274499485732) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919787536) (lf 126450682986507) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926222913568) (lf 8633941016587685855284) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181492323) (lf 1008926169741606988) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 1130517869235929162) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10268778629) (lf 3391859) (lf 8191120057635816423436) (lf 10268778629)) (node (lf 32438747504683) (lf 1080947480969297944) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 1116992771199762486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192058031) (lf 9150666053121420951658) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 1080958476085460999) (lf 747682206444732442) (lf 1543675923)) (node (lf 62125695672337) (lf 7896017206044386557996) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972369429) (lf 1035947767908483130) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 1103469879702585366) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 109956800512007) (lf 1071961172301512766) (lf 84122774184073)) (node (lf 1499289) (lf 9150548925446248644652) (lf 1499289) (lf 1499289)) (node (lf 1126020317460381850) (lf 9150666030031676768320) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 16845684774) (lf 3211535) (lf 3211535))) (node (node (lf 3422871587) (lf 1080981567373705302) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 1080962874132234292) (lf 15235326147) (lf 15235326147)) (node (lf 130307497681093) (lf 1117019159478976588) (lf 130307497681093) (lf 130307497681093)) (node (lf 3211583) (lf 16846143582) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p38719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c547918f750c620fd46898e5f086206543adc81f017e1d6c3c352898f721f043a387570ece207494452d9a5024b3c04992c50d921b443169235200a3ea41678f6d1f163a4c24f80e125b203c496f80d1255e3e341fa8431102e20743a387570ece1f0403c800504ad4b7e91a8f25250e01bc1e980d306c2129412c8f930f7a072496ec74f25b71e0405f52d98e361c6435692d7a50a0b3c38b92871e4a3e2c7c78e93093e1a4c7308d15032a4b4605f877d0f021d1c3a7876710364a26944807881634a0491a90051f5202c47e692d0a5ab221c40d52c3a46a0f3c1e983d506c20c2c3ea87470efa1ee405f825925854b4e1588294a5a33e5c967c2e7259b0dc41e94fcd886e0b3c95e8453258a3f6c7e68f7f093e0fbc95d843125931f04428881ca57b023c96286c90da218b4167871b0e321ab495e92c925761ee43de87470e9e1f543c092cb0d263f447988fed093e072405f52cb8e2a39e468a8281060d4b2604782cf0e2a3ddc7918f7b092a1a4c0e48e791a2a02fc14087850fba0c1a962c06900d63dca95ec08f059e1c5c38a92bd092a1a4c73c8e611a2a0a0418387d50e8e1df43dc80bf25764b0e0ca8f22a57b1c5c7bb8fd12576127c96440b181d6024c21b9281200a3ea41678717015602c407280e9257a4b0c9628f771fa24aec964c7c10eae2074218843307ea143c7ef92c7895216ba962c71723963d4a961c06f0e2e4b0c25291cb01a60b9c7a052c380de3e3c7bb8fd105ce0f4c0698361095209647ef87c107ea1d5c40e8430a583095c95fc1f305314af6042806f0da61b24293837102b93fae0728feb24763d3a7f5c0e501560b3c7f592bb24763cfa95dc1fd04ad3fae07480e5016202ac3e08757103a3fac91d8f469fd710dc218843307de144c7f584531f914ae62898fa2a56f0fd421852b5894a4a8c0348717255e3e7c959c5af0a1e3e7430a83f508694ac614d80a6a55f024c38b871508f54aae13b92aaa55b0a0468a52ab857a029a954c03305314a9e034871504aa48dc0f98f8505ce0a62952c1a51e854a8e24f8f9ca46b025491a52a1879e4a7e1bc83d2973f1a4c7f84b9b8e2a2e6c3348b9ea53b01d4001814686130c2405f529b81360c0c3ba929991321f5a946d28d017d4a5e4438794a52b1c546bd86691aed4a4e38d87190d514a463ca928f910e1e02946c78323bf477c0a343098f0a0c243eec7570fb94a2e0e281c91e2d4a260038430a50f02340478f24a50b03a40708ea6a507024c053528185d649fe1b783d2a4fb3c940e28f06a4f7225c3c8525b80ce496a93cc067007e037c0b4927780ea02fc917d22f0ecd49d643787a4a4e71c541068298a4e30b2c03480bf24661e041ea874f079a1ef41b08254a4df48dc1ea83610799494e92987b8a3cb0c0c8f28254a4db225c3dc526b91321e82934c71d0e361c5416082c5012e0b9c9325267858a49961038298a4c7225c40b4827833202fc3d0875391321dfa005c1990f421e943a587530efe209c05f800b08d149863d481daa48b49143c2525f8e8e1d9c03a525d87ca0f3a92dc105017e1df43bf87810e8e1d2c3a787a90f421e540ed81990b1e052292cc25524af1e5c43787bea4ab051c03a879124a7225c3b347ab8f56494644c878aa49f227c43e523d8e2a025c91e524d812602540db524b809a029a924c1a51db5491e3cc81fd248b0954921c7570f81490645088679136219a91fc7c1017e1d5c3c252358e2e48d291ec2e7052948ee1b883e5079948e604a9234a46f07f412a5235822a0682919c303246302fc3ea922f912e1df2916c0e906061f543a3877d017e12447ee522b8b5648a62d881dca44f12747ee4879818a0f4a3afc75f10f1489637387650e61488e38b9221812a06828dac6e72369487e17783ce8fe71aa435884a70d1d1d8e3b187f2a3fb47f43fa47618ec2224a90ed2090ecb1d9444e521b8dce1cca8fbd1f70fe9486619892178e1e48561a9921391161f8644d87e08ebb22343ae880b07b11d963b288890e1d484637a842b0a3d483e36f87370e254836373870ea4171d9440352098de61cca903c1d707b548163b2880707b5480e1ed836b2403201c3f5c89f0fd51f8e3f183db0eba202a8ffc89d23fb227c3ef51fb865e0d4a8fcc14306d5220644086bc8f3b1d843ce51f7913e22228fac6df0e2547ce0f585d4a3e31d743f7836a907b227c41e4329911e1f8a18ac329062a034a8f7c30103aa0f7a149c2e5052547b620c80191026225c3a251eb8e5e1a5426fc89d113e21ca26bc4d7018e137a8f4c6f307720da28f3c01f006a10828f2c7b9112e1f528f1c3a30e55478621f904a831301b40798189010d477e43787968417032c06780388413082410586dca3bb1a9c35882e323b712b406951d98d961b5c29551d78abe472c8e751d581ee0caa8e9c817112e20aa297c2e30d1914a629786cd0a51172e2e5872aa3a3171439551cf9d4615bc75651cd8dc6090430651c781320fec8e351cb8b8e12942d551c980da03d42298086a38f128c23b4237849608dc01c51c58dda470e2ab870ea3830e9439551bf85d20a528dec20d052146ee38685f92373222c42bc89b10ad46de26484d101a546d63868731236722248d8c89f113946be376870ea35b0bf434d51ab866e0ebc1cd51a9841a0b9413351a785fa0a92226c42b0899) (ReplayFast.packedGroup 6 0x4bf624e8f72a5eb043c9114ee59dca058c781529f80de4a7a184c7150d0e1a3c348848d06114ba696e92a185de4a8296ec2f301614a7e1b88156a3bf477c942c0690f061efc05f867304b53afe14380bf0ea61f1a5cdcb9b1d7e3b12938c09705ce1c5414a8299053607cc938527d87aa0c2a934c069246e4ba412c4fdba51e48da7c4c8870f793dfe7838ee91d263d6e0b281469cf3038406d8e8097370a8c14f8f5a97331eb4573c8870ed5289603492fc90db18c47ba47c5893e3dca0a7c067017e4a440a7474b8e2e143c28e85af1ef502c605892f48e8f03a405f40b181621d1c8028fa925021c6c38c86d10d9221b435486251fce09dc10b8069059e1c5c1d6874b25e61f147c4926904724abc5cf8a251cc23454613866f24620cc40ca835123fa0e72510c89f0fe91f1697987c514424b941408f9694432e647cb486d81621d1c7d49281200a1c6c38c86d10d921aa43128f690e3609ec38e8fe70f8a0af4436865b1f2e0a747c4486d81322e6c14e82a31d8a03ac92547c585ce4a823a7c4431fc11d2e07080db250a4abc74040b181623c6c9408f7f25021b2436890051f521d1c57383cd06c202c43a780670c5a023c16781fd246e1eec3a587c7050e1c6c38c87150d521f1417e8fdb0c2a39e23a7d29f0e9e32947c6474f80ce0f341b09005059e1c5c38a86d10d92026431683cf01a20b9c23f8f6d1f1600d424f8615244635d4510825924fa1ef43a7878110da02fc1808676a53f3c1c652c2e7079d2b9e058930315ce4a7c7834ae7a6061d1c7d49281200a1b4436493090c5a2b9c94f8f6c95cf1c5438b809900ce0b3c985837907ca0f4c06882e708fe3e2c7a0803507da127c30a80e5037e488c6528ae7028610d440d928725b94c267c6929f85ce4a7a981c08f01623ea4940900507ca3dfc78d8f53037e0394984849f1fb549be38b8715259d48f607280e11d191d1e7d4874701ca48f41f28f52a47b1d1c97a923d03fa4014318806901223ea4167871b0e321c541e68361246e1eec3a587c7050e0bec17f86a91af51d1e802923d0c624c0c97a849b01223ea41679309037e07143a3829f1ea63b640d28f388f8b1c546ba866325291d1e0fe8069050e1f143e387470e961f543dd926f06054c2e1c6837f07994c2603482cf017e1df43c087470e9e1f543de92bb246e0d841e683d50cc60c2a983c351260b484c386523da60a48f47cb53059f2e49a4049829b26064bd4802849b01223ea438a82e70532497401981f324464c1493880e51ea54c160df81c51e3d4c0e0588f1aa6031f1c94c83069d7f0a7475f4189809e062297fc7151956198c65252fd807a01d290ad2150e194bee7ba92f98c2a3f3a058c0b125e94bde44c8774a46348c418352f5a5023dfa058c0b1200a4bce30a8fdaa5e30d8491b523b812648ea977c71701ca03a479f91cb1eed4bb68d88854a49f1af49278854a5d318547c552cb811e01a40fe92bb050e1eec961c8990f8d4a3e94787bca55b024c02b923b81e2029a3abc069257502c691a90051f520b3c940871b0e321b44364862d0eae48ec04980b105360a749568b990d5a03c495792c30c624adc7b152c3a5be4b1438b87151cbe19dc436874f0f7a4aec791856b1ee94ab614e829b011e4b1416787170e2a1a4c97282ff0502397c956866501e24b0c05f81951e714b0e04992c50f021d3c3de92bb1eae4ade02b80a6a55b023c9628f771fa23cc495d849f256e1ef25ccc715255a39e2058d23b0eae023c94092c50d921b443169235200a3ea4167871b0e3202c479181fd25761ee43dd87470e961f543e382870c623cbc95786ad1e6203a434992ca81631c6c3ab8b992476023c0589281258a1b24368862d200a3ea438c92ed0d5a4ba49778b9f012648d416787170e2a39e47308d1501464b8c337928508f6034496152ef811e1c5c7ef92df1eea03a434981fd24e239840ca8d14a5db1d5c91d92810d921b443169005255e3f9c974c7170e2a18c42b58e5e973348ec3ab808f01624a0436486d10c5a48d47d490050e361c6438b8715170a2ca45cc8f89050618c433786ad01e24abc7ba8f2f032a49c407280e125c6475c7a4523ba46a1c7491d81b6a59f026423d4f898e2a2e6432e8b9a8eaf4a0496290051f520b3c3ab92cf1eda3e2c749849f01c23e2476292e71f994b663be88970ee53e269748757259e3a4c7c5809325b2110421e8f8f1f1203c4975c059014d4ba63ab92cf1d263e2c93492d925cf110c7c84757a59e02c491a875701ea4b8a972c7150cba344a971c06f0e3a4af4043818302fe06d295ec71d1fd7013402781b88eaf40147c580b125021b24368862d1f521c6c38c86ad1f1e1a4c6de843f1f2102c60589269247a1d5c7cb4fcd80764a2403c82570ece005c3a3881708611d5e91a80b124d248f4943843725021b24368862d200a3ea438b8715257a3fac7e6875725c30264251847a9fd71c5c07280e101b63aec74091cb1fd54af695e80e901b63b42058c43725021b24368862d246a3ea480280b1259e4a1c96c92e1250a4af2970c757255f128c9574757859e1c5c38a92df0eae03940708e8d1d123a8c8eb86311cbd4b7e24d849f1f9d1d5e96287170e2a1d5c7b98f2d1f9e4aec31887bd1a26397c95bc74f032a4b6a3abd2df25761f0494487571d46207495b52df8e2e)) (q (ReplayFast.packedGroup 6 0x21bc400525fa4be1df29a7c499017d4d367cd83651e114d2e17083d28ea7006405f87530e911e163c28285269321443e652658e2a3d7c7c2809724c94d1e171868ea6874d0c79d5335840e4cd29a2c81b085d4d0e1cc8f98a683043494f533f81261c541568294a5b34b6405f533d8efe02fa99dc2e30d4d4ce67c283991f354cde04b922ea66b1c5404b82ab052d4cce36886c90c514cc603280d7013601dc5738776a65f0b841e7532d811e0a12995d223021e06ea994c17302da3b7a993c3b507b148be38a922ea64307340e5921b073a4c6645087f791361fda974c86f0f951dee402877aa4f321443bc5273911a202a917c20d05ca0a62902c8510ea9471678b872d1e393da605f922f00ed341e350868a8ec31d8441c4cad8dce1c323fad2050fe92236447888c992f1e1405f48a79e5248d478548439086214c4534837913620da47ec16306a509a61988352825304a413492e91e7223f47de49599f361c7438b87190e2a0f541f581a1034a00cc0878ecb1dda022c06d804301361dd444c87d706060b1c16482991f0d23f691a88fd0e3a1c5c36886c90e321c6c38a8959195a3da493c83eb0342069401981eb05820b1414c826b01a20ba431285ab0d52341c38b87150782324464b92ff0b224692683c7170e2a340468385911ffd32b647e871d0daa1b2438d837504c249cc1358379057a4c624acc8fd0e3a1b54364871b07aa4c644ac837504c249cc8e2495987aa1c546568958a4f31c5493c531f8d26345a98cc71516560ed459e5279995a33027b4c7151ed22caa47ec71d0e361c5404b8093058223f2905c0690e2a48dc12a92bf1e49471613582bc84d304a49748f3904d21b543648715246a09bc1ba8fbd195a0c5c7b4c3c1163132b61e08715076a31425e4c3d90fe7482c3fa42698e2a2cac18b830f19820f3c79c92350e2a1b54364826f06ea30ec1dc8fbc82534ba43f982690d821b4438d871502523ca41398f210c0e343410f8bc9070a0ddc6608959877230ea094d23505e61b0436a86d10d921c6c38a826f04e60dd43038c3b1a1a04a466083851ed22f22094c29b238648d41dc83d91e163e1c7b8880905a20d8c3f081288fe709a436086d50da21b2438d871525d23ce491a87f31f36256466083b918760dd41bb826b17923d7c303821f1a19256614d91c31f0a48d47848f9b0e3a1c6438a837907d630ec656836504d63dba3f9c29b23861c5438e87190fe633041bc838f070a0e341f58c3b1a322f2453e832f034a07ac5cd8d07042e47144abd21306a11fce91a86d50d921c6438d871505fa345c4ab83b918760dd413282610fe5255e17d82f50536470c91a871512b2255c7858f8724f20a7414f8f711ec23b2c0fe827703520a2474c8eed0f924c8c0b288870ed601d25dbc1eb07d51e2e348868684ff1bc42c9873284d34ba498c8bb70f161fd444f880704d23e6c1398f6107b24c82134d319176e3ca491a8f0b0536470c7c3827f0f161fd444f87df053a0a7c76581a91dda03fc134931d86620d4298ccbb70f161fd444f87df05360d8419b931f263a470c7c3827f02523dc493cc26b04de3d8414e8f9a82530d8498e829b23863e1c0478129053a0a847cd8ecb04f23a6407792351e16025438b87150342069401380351e8a06fc93c848d01a611fc1718fb309363f028e1c0950e2a470a094c09505361c547b0835104ee09cc74c8f9b02523b2c14f8f87040e0a5a094c0e1264648d478581a91dda03fc0b28a25263204a298fc361176e3ca498ed31f07a52ede1e08bb6a3870a5c5efc03324452ede3c587f5113e1f7c99383b50d821b4438d8715176e0de41bb8bdf06a2085c30391c2976f1b04368871b0e2a314498e8351042e4ca23c5c78b176e0e8419b932786620ed438a931d0e2a2f7c1bb8c50976f2edc79c53218d821b4438d87150c0e470c6288c9f043e4c728e1c37906ee2f7c10f8d6e976f0f045db4f69843e3da2656c27d07d206945cd8ec905423d7a5dbd235072e0eb438e86d50d921c6438a83b5176e085c135827306ea314498e838f071a0fac6568a6706a21b9c3f481eb1022325c44a91c2976f1c545db8377070a31425dbd2350d821b4438d871526422edc628838f071a32b453386e7264e4ca610f8607193d4c9e38a83510fd2204444a870f264b154463d53218d821b5436886c90e361c541ba8379070209945ef8d7d0c0e35d43738d6f043e17648dd478b873a0e7c19f8337066209fc134c26925d23ca474c92351e161e2c76581a9034a3bb47a28163246a3c2c0d28f45037e06a47768067028e1e443cb889710de1e243df8129246e011c7b8826d1ec11e2e150829f1ec209d47cd42698e2e4c847948095246a3c2c3c58f45034206940878ecb1dda035c0b282688f1748d478580df02d209a6991806500ea1d9c3b4889711321ee43c592371ee204a476582a1053e3d841348f9a825306a40948eeca64700ec01e8ecb03523bb2990d31f079e1c5498ec379070a2eda974d31f25d24c741e7531f85de0b84058531d87c63ea298dc33707820e7275ac16902ca3b8c0d28eb4913b227c44e921aa6331e2c44c8768a62f0cc41ce87f5113e222438653159e4a18c479751cfa39e3a22989c6b10d154c4636886c90e2a4c3e314868ea61b129c069530b85920b2c7b6530987ea0062981d26f1f9d) (q (ReplayFast.packedGroup 6 0x19438b87190ba6507c05f82d305ae4e647bd8f6d1e7e4cfc2de8ec1090a377aa0fc4ab019e110424884b11fce019403987170efe1e0444c88870f42206ca0c842f0a1e5074a0d815f02b211641bd8ccb076a348aa0ecfff0a3a3c6aa0dc1c7011a03f40cc5419838e3f9c046801507ea06741cc9398a82f4a848025415817e4a440a454138e321c6c38a931385de4c4aa08c71728214c3e23d8fb2858f1b443648715058e4c3aa08cfb523963d12a06c2ed2819503e220849100ca503416382ef05d23e1c7b881fd281e10bc1f683f528163ecaa07c715102e207444b885110561f0426382570d22183c342437386e60f4aa06c4910e2a1a2c347869123a7183c8e953f1893e1c5c2d7850f00ca4fc41f683f528164bec3a78432a8171c5c38a9409813211fa9f8c49f0e2e16bc2878065085e10d422186151ef1474e21991d3098d16a63c0888710361df444b882b0882019438b83f5276a10bc30a850f1ede16a434993f0a80f1b443648622a80b4b9468a53e5a806023403293e51f3e1a4c9185403859e0b647b752d780ca01cc7c28f6d0c2a4b5aa00ccdf0cd23372416c03b07ea121404e87770eea221c44c881b105a4d929ffc4a51fa14ff603882df01a54f167ef8ff30c624f129fdc7171e86472c7d04ebb8e2e4f2c8e58f41267e3aea9e5ced1267e3e3a76dcf99267e3b6a9e2c6d10d921c549e28f769fcf4f2c38b871527da3f9a9fcc2ed26253f26221843d1f914fde1eb8cc097331c5c24685ab0b620e640e38065092e124496f874f1fbe472c4728f491fc20b8c0ba8f9f07ae01f45cc81dea73b01949ce53cd838e02349e653f5895a3f727f3c56b1fcd4fce032800700f14fc62d884c6a6ef4bec9bb53ef894a12b47f9536580ca1c5c220842f26ca130a9f6c09927cd4fae04c87170e2a4f9e254847aa7cb023403280bf0f02221c40d871707ea4f949f480d10b5e143c9f3842ea7d3025c3be88970ece019438a8299040e3d5c01f807927cf110c7bc53e587ea025c03280bf0f02221c40d87170e2a185421a850f0b5e034414c81f3247d4f8e03293c8a7c30b6c04681c700ca02fc3c0888710363e347b68f8b00ca1c5c1fa8615086a4ed42878f8f27bf12942d752d387ea4b4c9aec4431ff54b4e04b80650e2e1c5421780790a1e00ec01f85af1db63dac06892d2a45f1e0444387bd0efa225c3b38f99012e48bc7c083ad26e6019438a935d05ba07d49b1829904aa0584014803306c20d940ab8f1ca7bb4cdc7cb53db86ca1e629ecd3d71f9e3e2c247939b1fa14f5e24b84911f1a4e6c7ef53d5859a0b5c7b753d38e321c6c38a82e90d164e8435852c180ca1c547b98f8b012e0ba496053999f1a4e6c9cc53d1895a4f3e36886c90e2a0b8c98753cd820a0d940a753cb8aca3ffa9e4c615247d4f1e3348d16a78b18b49e1c6151a254cfe16e933ea747026438b8715094603ec9d1847ea78310bc1f6847ca77f00ec04f52d18c2a4b429dec065246d4eee57387c8a77312ac93753b5891e01941fa93b4a76f01949dac44108614ece91b87b925124e9e44b860f0faa4e9c34352eb85364baa9d8c0650e2a48bc14c8f7b040e0b5c9c68f64a75f038406b8ec8a75b20ac26248e5894e1c5434586a127424eb447280d300e24c42472cf9f0e3a1c6c47253a18e2a025c14c8029274123960498ecf05820a7c47253ad9f3e3e341d6871d0e321c6c07c80f11e920fac9bdcecf05820a7c9bd53a18e3a1c6c38a8097052a0a6406982072741163e24980e300ca1104263858f08654eae21780772753143c0b08158a74f1a4418553a38056034a984c08d0e3a1c6c38a83991f26025c91782e9052a4e7c14c8f7b1fc607cc10382d71eca00fc9848fed094e4e8a984c06501c6123c05f877f11321d249848fd6a74b4b3c7d95245a48a02fa9d1c68b01a61a849d0c0f105894e7e04b871505d20a6401b8717095611fa9cec60f247d4e6603287151f1a3f7c04b922f05d2038c9cc539b894e1b443648715012e48bc174930ea7330a642208f75040e0b5c7b1938d817e00fc9c653978e2a1a2c7ce86a11fa14e56800851d1e393f0678e8fc1020a0e640ce539388be335a9c8c787017d4d0e9a98f8705aa3f028e2d2872686067408291c4a6874d0c1cc872d1f254e3e05f938d8efa225c3b38078a71711040b28076a71305940a4538782524c5479d53858c6211b29a9c2d326a54e0e1698399002a005c0ce846705114b4603292d0a70315ac680537f8a3a053a96fd2df1fba125c7f4537d8efa02fa9bdc3d707322c7a9bcd359059a3e1a9bbc1fd247d4dd61cc8cfaa6e74dcc16c82db1ee14dce7c082d71f814dc630a92baa47f48fc12b536f8da21b2438a862d1a2521fe44d887f0d7949e604d92790f814db60fe839905360a129a8c3b926a14dae38b8c49078232e29b1c06526c54da61cc83c8a6cf2b9c3ec53658a1e16c42d45363807e01d29b0c16901be0b2c3cc535f8c1e1a3a9aecf99266a3daa4fac6c90e321b4c047808b01223d047628f8d1f164abc28e85310ba63e3c2de89f4a6b7019493b535985a60b247cd525f80ca497a9abc6311fc54d5601d803d1d8206a4773535385b63e6294ec3d7061549562de84c68f3301943cc88510f820954009800524a91e66032876f0f324a72913c4a1244d4a3e9478258a6a31c5c1da8c329003) (ReplayFast.packedGroup 6 0x11041e783d5271a0a5414d8065017e1e0444387bd24664a9e06883d306c2032c9538f6ea71b019438a8f851eda0b2c05f9399274e1df27d7c4ad1ffe12ac06880cb088205f404680650e2a3ebca0f8299040e508c7b88f9b1ec20b2c9c65423896205f404680650e321c6c38a93d5017e3574a10c60f25d71ac43434faf8956031c06880cb088205f404680650e2a4d6405f877d1aba225c307882b0d0e1a4426384c51f8a3ecc7cd8485090248c476592eb1f5d507e255817d011a01947c28f8728370b3405f94212833144c7c8540da4de3f7a981c48d0922123c98153ffa7fe4f847d893f38e5a3f5a9f0cfdd2783129c7e84f79817e3de43bf53bf895a129c7f653b78baa16aa9c2c52d0b5d4dd63188fcea6db110403287170b5e16ac28785b128194d9624289a0a6bb0fd49c252d18e2e33ec2c98cf4a57f071c7d8528f833a000c03c4fd5838e07247dc4fc58b2650820bec26f02f935763c0888710361dfc44c87a1276a4edca0c8fb282fb05f4683c2e107c60f3a665d28f017d11ae168923688671c541718d0682fb3ef40be848d279e0c8638b848d0e2a4b3c96f417d864205f423581c7011a01949e79373017e1e04443881b08664fc43be88970f521c5c2d585b11fa2472c7a38fd5140b05d40ed44338e2e16bc28780651fba4d74219446b9fce1c5c36886c90e2a032c06884a5095a12a49f793ff1eee3f7c31686151cbe33fc31883b50cba4f846ae8e61063e0a52190c46b279e49540e3808d00ca11ac9e79373017e3f9c38b86d10d921c543168fc526da18545028e5f19fe0e64396865d1f260c84730446b88d64dcc7e286d10d9218b466592559ef648be3968f809997071c0468065017e1e0444387bd01a2032c7f387170e2a332c30a8cff07320f043968f93257e096a665c1c7011a019405f877f11321e847f3925488d705f42538ff082fb332c2358f7102fa3f9c38b922f0b5e16ac9e7850f0b6240147d887170da21b2438a8441103e185431688171cbe225c32e882b098d48be7f3808d095a12a47d890051f6618541fa93b526ea3fee40c8f7991322092235c46b199712342488495279e3f72235c17d08d64f3c9b987170b5e143c9e7808d038e019405f8781110e206c40f877f113220943be889710561d9c2d585b10e2a3f747ea844b0986332c9678fce99973f9c04693f3090a4e14766933f1f15207e0328441086511ae0e3817d1fce023403284ad09524dcc05f877d0efe1e0444b8899110e20ac412881b08d63dcc7ba8f8107ea3fec9b2446b811a071c03280bf0efe226441287c70efa225c3b984a901a2032c7f387151ef211049fa8fcf103e11ac2348631000e332a7bcc08d038e019405f877f113220943e3877d112e1d9c36484ad0da218b425480cf1fce3de47e7881f27e611a27bcc08d038e019405f8781110e206c3bf88990f421df444b87671fce1c5c7bc8399033a33fc07e80150006041430a842f00ee4ea478e4f79811a071c03280bf25a248ba0bec17d1f623de40be93cf1f894ec607b80d286430b74190539980ca02fc3be88970ece01e4002923e86431c5404b82950642034a7bcc17d1ef23ec29bad38508d23e1c242933f1d953de60be8fe700ca3de47e2536d8efe22643d081c71fce023492ad22f238b0e640cd4fc59fae1cb47ee4f79838e123406880cb011a1c542558fcf1ee60b5c05f877d0efe225c44c87730f421f1c412881f08d2001c9c18ccb9f164cfc14a8ecd0536027a40fc2d7018e032c0468481090a3f14766933f00b23e2c9b680a682fb3f9c04680650e2e1b443648715092211040be93cf26e618b440f8fb91ee240140e48615017e397c3be87810cba225c443882b1036131c2c98432903f05f49e79373088212447f3808d0326019438b8715038e02fc3bf87811132221c3d0881b0866143c40f80f71996026423f802b006a034c16e91c5030a0562665c781110e206c3bf8899104a12447f3808d19964edc7bc92fb0c2a11a47fdd385090a3db499f8ec09ef340042898ffa99970fd47f1872d1fd1207e9e78781110e206c3bf8899104a1e843be88971056071c38b871519964b3c22084911fce023440f93b725f618542368f7b1e7e196c92a4ccb89621c642e98fe70e2e40047aa922f0b7a4dd240fcfe7011a00540cc4433885e10cc1f683f528164bec7f4417d82fa3ef23bdcecb267e3e1a0bec441092212c40468065038e1dec9b984af017e1df43bf8781112e226444387670f42206c40f850f19963de49cc816102fa01dc003803d276e3bec30a8ee6a733033c06587170e2a0564984c03508f93de60678fe703261c74a0d8159030206d2665c08d038e019405f877f11321e8406880cb1fce064c38a91c5272a4ec414c851d03e64f8c782481f8f02221c40d80cb0882124403287170e2a4f023bdc1c709220234032877b103e02fc16b8f7b0a263de240fc77b283e12ac0e380d1019e110424884b11fce019403987170e2a1df43bf8781112e2264443876710561e8440d9419276e183c3438691098e16c440f816100ee11640018ccb0b264c2240fc0c707d207c23bdc4ab038e03440658441092202340328715284202fc16982d727323db41fa933f052a10bc760829b103e12143bd93bea84301943bf87811132221c3d0881b283210baa0fc4ab038e12442588fe7011a)))) (q (q (ReplayFast.packedGroup 6 0xf4c36886c906de18a200ac17d1f3a05f47cd81c7011a01941e78fad05b602fc3c088871036001c40b93370029205e7d68fa10b5212949f843cf82fa3e6c0e380071f42129c1e7933705da00549cb43cf800e05f47d084a71f36071c7f3808d00ca4f5405f877f11321e849e99339033500567c2801508863e8a003d303000d01f61cc83651865001e0be807d0162001a1b9c3b50615001e1b98007079e3ec499b84b102fa1c6438d807d0d5a001c7f387171fba3e2c34983991a050f3e1b984b102fa1c6438d807d0d5a001c7f383ce8ed7023403280bf0f02221c3de8fe7246609541b09350879f1b443648fdd0c5a1daa1b9c17d000e3e7203ec007096201f417783d306de05f47ce941305de0f4c1b0808d00ca12b47b98fd70596072493880bf1fb63e2a03ec007096205f47f3808d00ca01f41b9933706124de425684ab1faa3f3c7d88f8b017e1dfc44c87a10f8e20949c1848308d10dce00392bf000e01f41b9817d011a019438a83cf1ee24f4c1658f8703fa4e74347868501920314348923105360a7c14e8ecb256e3d821e7c4b102fa1c6438d86b1079d1e2e30b887f10c10f3e0468065000e01f416680bf0efe22643d083731fce1c5434283cf07320674009939d1ee50f3e003807d06e61c5434582e91f2d0dce7f3808d00ca1c5406580d1095a3f547b98fb105ae02fc3be8781112e221c3ea87bd06e6183c343869124620c2c14d9351052a0d8491b8f8a86e73dcc03292bb258101f60be8f9c800f12c40be8fe70e2e1b4436487190e361c5400386ad00fa4a04802862d0ed611b47b786150173197472f407d896205f438c871b000e1ab405c84411fce019438b807d266e0dcc1e78fd5200a16bc2d586930ed6143c2d891d2879f001c03e933726863f9c0be84b10e321c6c35683730172023403287170e2a02fc3bf8899104a0f3c8028f870d264d74505930e879f001c03e93372686023403280bf0efe22643d0877d112e20ac3b38fe702fa12c438c871b0d5a0dcc05c84410f160e641e7478b8e2e3e6434984c70e5a16c42d58f9280fb12c40be87190e36001c35680b91fce023403286d10d924dcc316807d017e071c802876b1f3501f636486d10c5a4dcc25887190e361ab422087170efa1e0444b88870ece206c3de881f0a1e16bc2d4876b272a01bc03e476b8d2611b203ec50f00ca3e049ca807900fa00140b0825506c205722d4cf9b1f5a1cb47d24007817212c40be87190e361c54989817d096202e41848717000e071c7ea85af0b56143c2d8940e86131c6438d871527f1001e05c844102fa0234032871506124d6405f877d0efe1e0444b8899110e1d9c3d0881b0f7a0f3c1cc8f71273248dc03c807d0c1e0d8400381610d1e10bc066850f028605747854015811a01940be9359017e1e04443881b0efe22643d0877d112e1d9c13e8fe70e2e4ce44a6819d01fa00540018105085e01dc9d48f08861305f418485a927aa0b2c7b845a9861202e4220808d00ca1c5405f84c5273e0ba49af8d5c898b023403280bf0f02221c3de877f11321e843be88970faa1d9c7f387151eda3e1c9cc80790c1e000c0028685033a095434883af06150c260be8f9b1f0a4e7c1749422817312c40be8fe70e2e1c6438d871501724cdc18492810d5a0dcc26281c71faa40147c384a90d263ecc3188e62898b3f9c0be80b9266e0c2494084b10e321c6c3568373268611040468065017e1df444b882b200a1a4c263858909890f3e7f3808d00ca4a3a1b9c7170e2a4ce47d68d010cba340a184c0b901a212b41848fd506e64a2a184c0b901a249fc184430d9f4a14747844309895612b4068844102fa3f9c04680650e2a0c249ac80bf0efa1dfc6ae88971132183c41587a10d0e1a44263830d238a3ee2186c4410b723f147db4309895612b405c9337088205f404680651f0e3e4ca0d8f8481731104258817d1fce1b4436487190e3602e4356862d061a0c240e3900508da1a4c1e78f9a88db1c5c38a8e630cd239821e7c0651ede4a9c30a9288861305f405c80b102fa02e41868309011a019405f86c90da218b425887190e361ab4220846d079e3dec7b88f8109520e642d492fb280911b60be830d079e48bc7b843cf811a4e6430a9004861b500c802430982fa1c5406880cb032612c422080b906120a5414c829b006e023403280bf0efa1e0444b88870ece206c18684af27ca4b4c7f4430d8e2e1c5423e43098d921b4431687190e361ab496b8f9881730344220817d00ca1c542568309017207247ea8f7b1f4a0f3c1e983d506c20c349d98f92861b0344065871505320a540f9829b23c90c2625680d102fa02340328faf07a60d841848f7b1f4a0b2c05f8fdb274d0c260be830d04fa0c2498582d11edd0c2618680d11f5e0f4c1b083cf07aa12ac220817d011a019405f8781110e206c3de876b06124ef47ba4309811a019405f8781110e206c3bf8899104a1df444b882b08823f9c38a83f5276a11b4217860f0a1e1a1c18486910502131c2d892d08ed703440328f9f07ea10bc28e92cd1e110c360688faf079e0f5425580cb088205f404680650e2a4e3414c8295040e0a6c9d3926505963dd47ab803f00f21d9c3b58897110e205c3ec93b5061a183c3c5526581a205f40328f9f24ca0fd401f80790ece225c40b92b9085d4e9e38a80d10196) (q (ReplayFast.packedGroup 6 0x5f417180070e3a1c5c06a8f291f6a02540d08027021e11ec00388a71e521c5c04a81a1021e3bb40b293230252019424684ab095a3ecc7dc8b991f610356219817d05c6001c38e871719fe03542c7cf31098b02540d08027021e11ee6ae80d281ab10cc0be8cff000e1c7438b80d508f63cb404a81a127fa043c6ae447b886605f467f93ce81ab1c54171843302fa33fc34586910d1e183c26282d3011e001c032871709224f3c9b6819b017e03543be8781112e221c415881b0b1e3cd47f1809508f533fe00384ad033612ac24680cb098a0b4c047843305c6019438b80bf0efa1e0444b88870ece1e5475d8cff1e624efc91a81a11e2203f4087851d27123bca75dc00700ca1c5c796923503423c340878eef1cc300f472fc16500e933fe00380650e2e03547978fe3246a068478780fd021e14749c48ef091cb48d40d08f0f01fa0d949bf44c588660b8c003871d0e2e239426293371f1e3c9498180950342043c67f93fd1abb03bc07b81ba99ff001c79292351e0e1c5c04a81a1021e3ba40b2803d0252019425584ad06e63e4c2d48b9988ce282e220851d00ee2536217875ba4c61d9a219c4a708650c8600387170e2a3ca47c38095064113169e788e505c6001c06584ab095a13142d4837303360b5c3ad48e581ae038c9e5475b891a0b8c06a8ff08b53001c38b87151e5a0c847c544c5800e1c5c38a8f2306423db21b9c0070e2e1c547978f8d06434aa40d040d5800e04a423180d48337072c0e78f17246a3cd206ac0910882019438a80af017e183c3be8687112e1a449d640af80ca02443ad93b4800f001c06f80e1015e03547a180b105de497206acd07015f001c07180e101be02bc06a93fb0b5103567de8fe7000e038406b80e3015e066c1b982df27460c8406a87170e2a0e64680894f27fa1294262877b8e5a4d5a262c0af20090dce1908fe7000e038406b80e3015e066c1b98ecb200a4abc7d98631079f3dc480287170da21b2438a862d1f62185472f43738e2e3f9c1908399015e1c5468086d10d9218b467f866920090c8600380e11f52001c06b877b000e035c06f80e31d7602bc76d82c78e5a3ffa0cdc7170e2a3e847da8ff327960e643968d011fda18c47ef84a9281902be00380e301c203547f387170642129c21982c7275e3e6c0498399129a034c1768f6f015e207c619934d071a29d40ab810d1f4605cc77540af8642129c219800701c603841638f9b07323f9c38b80d5275e024c4a680d305da3dbc05680af03350c86003817d81c63fc2003c17d000e02c400a8006817b0f5c65c4007800e0c841b98007079e02f417693b9098a3ec424b8fb2898b1c549dc8fe70e2e0e6447293931a0102f65058fb114160f3c262837302fa3f9c38e87170e320e6405e91cb07d632e41eb8f46817b2e6438b8fe706e60e644a680071ef602f4619881f06ca3c5c1c68a7502ae04347fa81731de902f61cc8fe7017a3dea5ccc37307323f9c38b80070b2a33ec97e817d0e3a1c645cc8bb7103d2e667f380bd817602f40cdc08d00ca0d8491b87c110a21e9c0cd4a0b879e13141b98007091a1c5c38a8497274a001c24e849702fa3f9c1cc8a0b27d62e62505c27d0e3a1c5c38d8fe3255e0b0476a886d853e2c9a262c17d098a3e7240fd35126d51316003817d092e12747cf93eb1f490dce1b984c4902f0f5c9b544c58642001a236d2a31f590dce003817d06163e2c24e93d727d63e4a185c48d27a50b1e7d08f8505d24e82003c17d000e02c400380158cb2505a003c007098a0234032801502fa0b1c99b9379017e1dfc44c87a127ba3ef47f3808d23890b1e00384c5002a023403282c726e602fc3be877f0f02225c44c88870ece1f543d087bd061611b47d88fe7000e4ffc9b987170e2a0e64680926f06e61dae4368f8086e7001c262808d1fce0e640ce800301fa1c5c4a68065246e4aec03a836106e605840ab8fc088db0c2c7d8830b1ee60c2c00384c5011a01941639373017e1df444b87d5002a3f9c3b5846d1fba0dce38b87150cd2198c1b98d008ed70c2c7c5446d812e02fc3be88970faa1c54665923f06c207cc9a8829705360c0a185c007098a023403282c726e602fc3c088870f7a1dfc44c87a1061611b41cc8f7126e24012236cfe7011a066a185c6c9058e1b443169373000e131400a8fe7011a019438b871506163dc47c39005012e185472f923f03e6197414b829b24610c2e00382c7098a02340329373017e1e04443881b06163e047b6846d27e21cb47bd446d81a24fa2185cfe7000e0b1c36486d10c5a1314046806526e602fc3c088870f7a1df444b87d5002a1c543b5809708da1a44918830b05364d4414b836103e60952236c6c90da218b47f387170e2a401430a80b908d91dae38b8f9924d218541e08cfe858f001c262817d058e1dac9ac8fb1011a019405f877f11321e847f391c48ed7001c26282c7278205f49e98f96898b071c0de94111fa90b1e16383cf02fa4d6400a8fe7011a019405f877f11321e8426291c51ee113163c088870f7a1df444b87d5094e019438a923725760d8430786850d220c2c9a88fbc879f001c7f842c7802a0f3c253939b058e3e1c0e392e709890f3e00a80070e2a3ddc7c78fb505ae025c1748299052a071c0f9829b0ed500560be801501620054003817d1f420bbc25387150d1e) (ReplayFast.packedGroup 6 0x1e0c12d80be9e23133c358425b8daa1b241ba80d5000e04a438e87170e32123c232825b103e472c1f54ef381aa02bc3a58f17012a48d40be87170342009c0878edb05d24f540328eef1eda4d547828ee71ef6023c0b292fd24ed3bbe06a874b1e2e025491a817d0e2e068408793d509893b6e38c871b0e2a1a2c06987bf0d61131678684c51ddd1efe38e87be8e9702bc06a871d0e2e2e6404a81a1004e043c3a5830905da034c3dfc0f901e206ea3a5c0af173248d419080d502fa1c5c04a81a1021e4f5498882e9029616e67ba8f0f1de213161b281650f310c8600387170d921b4c9c2819a82fb037c07092a5275d052e1fa849701224f5438b80950342043c07e923500ca02fc3be877f0f02225c44c88870ece1d243ca87bd029605f416fcf051dce1d2c9c4417d8e2e02540d0810f01fa48d403281fd003200f476f8365246d052e38b80950342043c91a8ee91e0e052c7b640af81aa001c03287170e2a032c068848d094e12b40be819b015e48d40d08033021e0a6423d82df1f9e3c347778091007a059493b42df81aa034438a80cb0e2e02bc0d08033053211ec0879235000e12b40cd84a705be183c190447ba6b24de47c243219db63fc216fc7190e361c5497542db82fa01947748f071f1e00f49c5425b82fa3ddc7888ef30297059451240af800e12b40cd84a702fa123406880650e2a3c9c7978f311e6a3cb41668091015e110405f860f0efa1a1c44b86911056131c2dc8f3281ab001c09480650e2e1c5406a814b1e52229c802809503424c8c01a810f1dda059412d808f05aa18c47d9847f1f62123425184a902fa3ed47dc8441039a3da212dc14b06420b747c3414b81aa1c5c38a82db02964cdc16f84c5259e16a20a5c2db000e1c5c38a847b0296026423f8f2d006a06820a5c47b01aa4dcc16d80070252019438b8f17012a48d40d084c501fa043c16e8fa30b5e143c7d78fb70c623dd47878ef103fa0d940b2814b0f2e21bc3df92f904b53ede91a8f8d1e0e072c7b04faf80ca3c747cc8f8103960d949238f569f470b749f98f209ec31c5c04a81a1021e03f491a800702520194048849b0c623db47748f0702ca0d940a3879710de1e0c05f80df01ae3d040d28ec49e43001c0cd8717012a068408780fd246a01947cc90011eae023c913879710de1e0c7b080be88f70b6c00387170e2a3e8c16d871708f616bc28780d526e61b243698f21246a14b2790d2df000e019479d8f231e5e16a430a83f5266a10d4790881d03ea21443e0825688f70b6c00387170e2a11ec7d1c09908fe1dee01a92231e7111ee06a937305b6001c09492df08f6131416e83c3011e1dec7bfc717012a068407e9235000e066c78e93951f020d940a78f6181be035c75d44c58e3a1c5c26245a9800e4e1a16dc26f000e0b6c7ad80d1019604a438b87150b524f8479681a100660a647c586311f9e4e8c7e84f5b81a2032c00381290e2e1c5425293ef09523cc47ef81a10c6200cc14c8f8e8b53035416d80d10b524e8c75ccff30e5a3fb22d4c007033603549b980d1019604a438b87150b5248d40d0803301fa043c14c837301be035c1e18ebb0c623d240d28ece87870f0c7c945a9891a0344065800702521c5479d8f231e5e4c54048933f05323ae40f980d727c50b6e137800705b616a40cd80d526e63d6a2d4c0d10196001c09493f509524dd42d44f5b81c6123406880cb00ca1c5c38a8f17246a068401980fd021e0a647c58f731e1a3bbc047836502ca4a321b9c48d000e04a40328373011e02fc3c088870f2a3d5c3188f751e1e3bd47784f5780ca3c7477d8ef51f010dce24680d10196019403983731eda3c1c0488365017e4a447bf4f17800e3cb276dc44101c6123406880cb00ca02bc1b98f0f1de2023c01e81651ed10b6e06a82db04de1dae068871501961c5c0d080330532043c07e9235000e04a476d84a90ed63c2e0e58f1d1e1e282e3188f068ed74d4c071848d000e04a40328a0b0b1e023c05f8781110e1e543b580650c2a3c7477d8ef586ca3d6a505c0e3091a03440658065015e3fa47ba83731e1e282c7784edb8e2a032c38b81a1006a12c423e84ae9d7749247aa4a0b811e07f41b2816523bd163e7cc86151ed90f0e3968f9885b7001c0948f3b05b64cdc98a84a907850b6e0038f3b05b61104071848d02523c8c30a858f262a2396254847a8b1f001c032933f1f9a3ae223dc0071e760f0e3968f3481ab001c38e871705c610cc0be80d51e523ed404a81a1004e043c23d8007114e3ca438b80950342043c77681652646019424684ab095a3ecc7dc8fb107ea282a06ac43305c6001c38e87170786163c1e180d5000e3aec38a82e30d1623949e74ebb8e2e025404980991d724d9479748e5864e4ff21e1c0d5086605f400387170d921b4c065848d095612b40cd8ebb11ca3cc49df8fdf246a06840488f110a6203f428e8cf507863b6a75dc007095a066c24680cb086605f417180650b52023c16980bf0efa225c3b38eba9db70f040a748e584de239267fc51d2711239600384ad033612ac24680cb086605f4171871719fe3dd41b98f2f1fc60b5c04788e499ff001c256819b091a032c17187170e2a2e6491a81a100660a6467f82d31abb0b5c7b64cff87ea0244220843302fa019405f8781110e206ca0e842e9733001c79c40d58866))) (q (ReplayFast.packedGroup 6 0xb4e13c82d2878710dc9714321a78a3f42169c0070da21b2438a8e911d323a8c75983990c6218b49e18ea080e74f3c00382df095a001c169807304f23ab2169c00704f23a8a039d2c5091a01cc12c814b250e0b4c44c877f103202fc13c832086e718a434343218ade4b14256848d0866001c38b87191d323a9c750839907ea0c842e68cfa8643164c19042d38ade12b424680cb01ee10cc38c882505b6060c1698fb51f620fd423484851d96013405383170b9a07c216dc7a10ade001c8e28e9880e710cc0a582db1e623c7c0738073279d0b6e9e7843304b2052c256807305b60f0c1b98f4f01ce4efa1e1cfdf01ce3d221b9c3990e32174c36486d30ade149c9684321898210ba16dcfb501ce3d12169c7a10ade471212cc00704f23a4a0a5c14b05a60b447b8414b9aba3e1a039d2c5095a12342199287017e01cc0a582db04b10b7e13c8e8885b712b47de8361000e207c13c91ce84b3123496280bf0f02221c3de80cb05c609649058f2282fb05f41424259891a4b1405f8781110e1ef43bf88990f4212b400380d5073205f413c82551d2105f600981fd033a3dd42b78f7a82970b8c38a832526661a1a06ac007017709e474c40738f0621bc427848d1f1a3c947c58f8f1f263d042b785bd2832167a00ac4ad0611001e0398007002a02c2057c86f0f1d005600a8006815b18c480240739a0e001e00387170e2a01cc7948095034200d4056847d1f6502b60038073114e3ca438b80950342043c776816501aa05f49918129012202b47b893371f0e11ec3189005015e4d6c0e681bf1f723d1425691cb061102be24b8fb0815b02440038073114e3ca438b80950342043c776816501aa05f49918a250ed222643ba80ad039a06fc7dc8f45282206947658485013902b606a80731f36001c4538f290e2e02540d0810f1dda05940be8a250ece225c3c8877d0596024407e8065017e052424684990a1e16bc7dc407381aa001c38b871500e602640568071266e11ec9dc80af27ce066a057c7150e2e026400380af02963cb2057c7150e2e026405780bb02974c240d040bb800e019438b8f271dfa4a1c79d80e1093e02fc3c0888710362394a0583ed07f63cac21e842f0a1e14742d78f34815f001c03292351e4e4a1c79d80e1093e02fc3be8781112e221c3b3881b11ca502c01a83ed07f63cac020843d275502b638b8073000e019405780ad0176066c25485af28160c8428783ed07f648d47958f2d1f9201044a68078815f03549ea871700e6026400380af1f3a3cb47b980e1246a068408784c4815f01cc05787150e2e02645cc81a1006a11fc3b584a309523ae2057c00709561deca054073800e04a40578259266e16a491a8f0b015e096499b85a90e2e02540d0810f01aa05f491a800702524d4c0a5806500e63f747878ef11f1a00f40b2808f24be19bc05f4073815e096499b85a90e2e02540d0810f01aa05f491a80070252096c9a9806500e61c7438c8091061a0b6c05f8499093611942478efb20023fcc0b291cb07d63d540c883d715150b6e0038129266e0c34032877d112e1d9c16d86311cc23ba216dc77d112e1d9c0328e611df509660a58f17246a09640e58f0c84b30354057814b26e63c5c38b80950342043c0be92350b7202bc9b980d502963c5c91a86d50d920dd416d82590936401212cd1c301221c5c04a81a1021e03f40be923500ca02fc3be8781112e221c3b387951eae0b7c12c93551e0a397c77342598122019405f8781110e1ef43be88970faa1dcc14d800702520c1c919865b26a248fc12c8463000a07d41b2809f1e060ac475b42df80ca3c247758ef51edd0b6e38b80950342043c07e92351ec23eba0a5c0af01aa001c094814b266e16a491a817d04b63c2c2d48717012a0684087923526a64b7c03282df05b63e347878ef1011e00f40b280bf0efa225c3b3874f00ed0b6e38b92350d921b4c9c2935300ca024405f877d112e1ea43b38007025248d41868717012a068408784a51eb60b6c41686311d6a3aec1eb81d885bf16a438b80950342043c07e923525be001c094806505be024405f8781110e1e5418683730c624e549c48efa86e701947748cff1f250c365058f1c85bf01947c68f0f1de23f8c04781650a3a505212dcf9f1f0a18c47d6414b815e001c5cc92350296066c190876b1eb5052e06a80af26e62e6438b80950342043c07e80330d9248d40be86d304b64e14057937301aa2e6404a923502fa1c5c0d0803301fa043c12d92df00ca0f0c05f8781110e1e5416f80af01aa4dcc5cc923507861c5c04a81a101fa05f496f814b061a470c14d837287871b4c36485310da218b40488fe91e1e3f8c97d851d13f50dce36486d10c5a01947bf92332462185497283af19950c367cf934d1e120c34048814e82972e6404a923502fa1c5c0d0803301fa043c12d92df00ca052c1e18f21011e4dda12dc71501a20a641b940af81aa001c38b80af0e96096c038830905da3cb404a81a101a6043c3df425b8e9602bc06a80070e2e3c5c04a92350342009c0878edb05d2096c05981cb0382066c7848edf1e0e3c0401e81a523963c5475b8fd126520a7c225933084b70354057874b1e2e025491a817d0e2e0684013810f1db60ba407e93d500ca3bcc2d7850f1dde3db47828ee71eea023c0b281490f221e5c44b886f0ece) (q (ReplayFast.packedGroup 6 0x4f542d48781110e1ef438c871b0e2a508412b4285800e3a44746923d00d20f5c91941df800e1c5c38c8e951e863e94075856f01a6129c2e98fa10b7a35641da8cfa83073dec2b78182814f02f47b6407d80e64f540e3808d000e1c7438d807d1d463dd47c6806903fa0e640ef80a71f1a3e7c38e87170e360b04767829f01b62c9c14287c711321dfc05f85991fc6472c7ef84911f9d077e7c683991eea01a40038ea300da3e7c32c93d5038e1c7438b871907d63d241eb80e501aa03ac02681950b1a12b42d585b10baa12c416d808702c2077c3d687af110e21bc3de87db25764a7437791ea85b71b443648715099e1dea0cac71719721c647f185910ba232ea06acf8d1f3e1c7438d937a80fb01cc38e87170e3603540ca91cb01f20f0c24284c501261d3c07c8717239601cc9ea81c7011a001c748807d239e3ab403481fd05b6061444c87bb0ffe16e4978881e8b7301bc0498399038e02341ea936906c2055c00f80fd033a1e9443787cb25620a12262c39900e64f540e3808d0e3a1c5c38d8715058213142dc829f01b62c9c4718b2b0ade11947bd80bf03fa1e12262c0070e2e473c4368e80890b0e6407c87172396001c38e871b1d2a3e942b7894f04ee0af47af8b270542492c76443c381f21c5c8e593d5038e001c38e871b1d263e147b68f9300d212642b783c301261d3a1e1c0071d26023476280db017e1df43bf889711321dcc3d080db011a066413b80031736026a0cac0730e3a1c5c38c871507d606547b68f6f1e7e0b4e1cc82d2832b1c6438e807307d6035425393d5011a1c5c03480bd0b5e143c16f80f10e960e640fe876b0f1e065426287910786121417d82850f92221c3de83b904a91e4624b8f46878701a40e3808d017e4f343bf87811e02226444387a10f8e206c1e18f468f1f001c38b87151d1a0b4e1eb8cc105a632e23b5c07301aa1c7416f80f10126001c38d8e950e9f013495544858e2a12121e1d383078610ba3a5c717094e16ac2d893d51f0a3d041eb80e50e950656026806d01261b5436886c90da6207c1ba815502a64724202827703291d2e0e3808d03ba1ebc437878327b202fa262c71507ae121666082d388c632ca0bec783017d02f603487190e3a01cc1f593d5038e023438a80bd1f2e0e647d481830ade3d3c1eb80e51982119405f877f11321e843e3817d053a09dc7b241838e321c741f5871719720f5c7a940bd800e1c5c7498e951d1a473c1cc80bc81ab01cc38e871b01aa060c7b6839905a61214053c76b014d12167b78f6d1eee1c7438d82c11d82121414f8b2285a7060c7b6839900e63dbc38e87170e320fac79f83d7197215bc1698f7a830701cc06a84c50e961d3c0c14747891e1d1a053c04d012603cc053477b8c521a123b5c2770579060e25687170b5e143c2d585b100d24f5438e871b0e2a0b043bd839903063e84768829f16562c9c2318b22830701a40e3808d091e060c7648ed301d202fc3c088870ed63b320c1c48f073203cc034806d038e023406e8485017e4f34591877d053e0a8444b8f091ebe20ac0c18051098610dc043477b895a1c5c2d7850f27aa071c0468f851d8a3e3c7c880db091e02fc3c08f8b110e1dae1fa843f26891d2e3a5874f809a024c079871d0e364aaa3a5c71d0e2e1c6c160874b073216e43a78fa11fda0a7c2b78b268b731c7438d82c10e2e3b2476a856f0b722c9a3a7c717090a2c8c66b829f0ade3e923a5c71d0e360b0438b8f851d8a3e4c7c7856f090a2d5c2dcc2771735131603980d527aa1c7438b871907d60b7c1698069038e0234262839903fa16a43bf88990f8e0a1414d858e8b5316a47d08f4b1fda03949a745a9891e02fc07480e71e85163e02680eb2505131638c85d30e2e3e147a08f931f1e10ce1eb856f0b7a356216fc71d036d03569ea81c7011a001c7488ea71d263a5403480e9091e0e640fe80bf0efe22643d087c7050a0a7c74080d5035a3a0c080819681ab0e6438b871901aa0b4e25693b6832b085401c40d58e32174c0038717239e3ab47538e8d0b7a33ea039c073000e0b7a039c07301a902ee33492fe80e702340e380bb25be4b140398715012e0b7414c8029052a0a6c99f933505a606541e7c0fb061b129406942d3817609e412cc0071d66066e3968eac8177001c16f8007017602340cd84330e2a01cc04b82dd052a0a6c99f933504fa4b149ec819584f2001c75180071d223a9c7478e8105ae011424280dd25b2027a039c6d10d921c54039819b270e071c7d98f711f0e4014318862d1f620f3c30a81951a25066e12c8f2927a2066a12cd3d11fa901ce00380bb0d920964368862d05a64e1c36a807306ea0e641868f751e1e3fa497d836518710c361698259270e1b54364807306ea0c32260c7170d921b4c9c2430d87321c5c38a856b1a0230cc3188f8106ca3c3478e830d0c2a4dba169c259270e1b54364807306ea3e1c7c68f6d1e0e0d9438b86d10d923e2c316858f0ad6323a12cc6d50d9201cc1ba82591e523cbc7918efd06ca1c5c36486d327a23cb42988f350a3a158c640425980e609649e8827900fb1b543648375000e1c5c7488e871d32473c03e42598daa1b241ba8f871f1a3db478383651e0e1c5c36486d327a23e2c2988f930a3a15bc640407384b201cc169938688ff00d4213447b8622034a1f6c31301a5) (ReplayFast.packedGroup 6 0x3b3c05fc08b01b60a8c022809a8143005405e8073000e3a8c1388f7504ee3d8c0fa8fb327aa48d4787806706ca09543dc88970faa1b5436483751f3e064c094871d0e320fac7a480e507ae30a418182810536470c7c64073832604a491a80950e3a1b0436a86c90e36060c138827706ea01cc05f81a5031e0b140d191c306be052c78d80a1173603f41ea81eb12b2024438b81cb032a48cc246849908ca16ac7bd83651625065606d8ed881fb1b0436487190e260e52050c14b0e361c7416280730daa1b241ba80910e2e3dbc7758ec91ebe3e149a68047054207d412a8b130f82118c4288779014102fe7de87190e3a0fac91a86d50d920dd404881930252207c2328467246a01cc9ea8195012a1c5c0d080fd021e02fc79f8f3d1dc60d940fa804704aa051e00c92050f8102fe38b80950342043c0e593d5246a01cc0a380e507ae02fc919877d0536225c8e187a903b2058c772829d1dd1051e0398f6f1dd63d7c9a681f524b2051a0cad2351e023c2478181c101ca0f5c919829b053a470c7834183800e3a6474a8195059a060a0cac0910346069491a80070e2e3a547438e791d023a0c16680670396010c0ca809b0eea22643bf8747017e3a9c24c91cb1d590656003829b053e470c7494183a46a001c74a923d1d0e3a340e583d725ea3a0c07f8163000e48d4743806701221c5c0ec87ad0f5e221c43787950f06052405f850f091a12642d78eac828f03fc0b1814681ab02541e740bd84f202ea039c06700d23c1200ac00700e600541388e88802b01cc003819500e609c412b83990306035403993370336005413580071d2a1c7438b871b1d1e0af405e4015800e473c8eb80148337001c74a8ea30e2e1c6438d8eb30336472c356819c84af4f7403941df806e109a06ac0d500e6001c0cac2711d31035638c871d03060fac0399337000e1c6c38a81df1d463e7c7a48f8d01aa0f5c1cc8cc1032a095c7f4865d0d52330a12bc04d266e1c7438d84ad0612095c13682bc84b3054408d425781ea4a0a0efc07303061c6438e83eb04e24cdc00387170e2a3a4c74a82d31d19060e13780728177001c758407380e63ce2056c097237d029e02991c880e701cc7de407d85d21a3a039c08d00e6001c38b81c727aa01f40538183239602b47518f751f3e3fa47ef8069092a03a434980bf0efa225c3ea882b03be063c079806d03e24af42d880ba83bf49f47cf40ad80e601f405381830e2e472c05690051f52126c38c871b0d5a4f540e3808d000e095c0ef8e9125de3ddc03680f3031e1a4c0f892bd0b62021c21b84c7106220143c38747076a256a0efc07300fa029c38b818323961c6438d86ad015a40147d482570da21b2431292f303bd095e36886c90c4a2e7c94a40bb810e10dc26340ad8e321c6c38b91cb0d5a4f540e3808d0da21b240568fa90c4a2e7c1bc871501760f049e39404817702ec653419d800e1c547498ea7073218c498f40ad87aa1c5c8e580071d663eb47c08ff304ee123c0748f6b015a0a747cc81eb033a16aa0efc3b52809066e003819a830701f41639004817b0a7459340ad9f0201a491940a780e601f49ea81c7011a1c5c0538f751f3e3fa47a4806907ae039405680bd1fc6060c2d592290f5e21bc3c187db017e199494e4183891a095a05ecf49038e023491380bf0efa225c3d481dd0b763f82056cf9f1e920f5c0038ea300da3fa438c871d07d61c6c38a82f11f1a03541cc809301d633040ca80d30cba12943568cc2814f1c6438e807307d601f405380ad017a3d4c9ea81c7011a1c5c1eb80e503be3e043e281830b5648a43d7886f0f064b1405f41839f021b4436487190e3612943568f770c5a060a0efc0e507ae071c046871700d2077c24d80bf0efa225c3d4922b04af01a404b871501a20a5414d923283bf01a407283d7038e023438b819d0b5648a43d7886f0f0602fc24b8fdc833b01a404b871501a24fbc14a829b245902f6039807d04b23d4c92a87190e3a0fac38b871507ae02f42b58d5f0cba4a4c6b040bd81ca01a49ea81c7011a4004913856f017e205c3c08361110e1ef413b825503ea3daa056c71927aa071c04687171ede3d0c2368fad0e5a3e9405680bd0b5617540ce8f9d0c2a4ad496480d8833b025c38a81f303ea0a5c1588f5e81b301a412b40bd80d23d0c04b871501a2129414c8fa11f3a07cc07393c8815b01a40e3808d0e2e3b2406c80bf0f02221c40d80ad01a24aca056c0970e3a1c6c38a92670529029e38c871d00e60fac03e93d5038e023436886c90e360bc40ef80a7017a01b416f809301d6034c25286ad258a18b412d839906421d1c3bf88990f421f1c05680130ad60672056c0ad0511096e7cc8f411f1e0f5c0c1c693252902f600387151d663a4c746863107324fda053c07300fa077c0538399017a060a0efc7170e2a096c99c938080fb01cc38e871b0e2a01f404b82e9052a0a640148207058a077c07680d3094e1b4436487190e361c54358837283bf01f41748715012e0a5414d807327aa071c04681df1eea3e7c7a4806907ae0394185923283bf01cc03e871b0e3a1c5404b82e9052a0a6410382c503e600a414d93d5038e0234003830b03be12b406980eb050a3a520efc7190e3a0fac9ea81c7011a1c5c0ef828501d6034c25385d3258a0b6c7bb8f3f08663dea16dc08d038e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc3984efd85ba0aac77dc20705213bd60288086913b22744444ef3a346451c30a91949de317f4777d1b90e193bb603785289dd7176c2fd49a99dd625ec20989a89dd7105420789889dd316146e64de98b1637a2773c8a70c693b9634b8ee38ebe224276fc9b3235d3b6e63d858319213b662ec85df193d1ffe3ff8ed902ca05cc87c863121b13b6676c816d213e18c48544ed9a16618c48634ed58c2a4172769d2f70139205602488149da3025c17380d285c30b841e84ecd818a0f42765c06728293b2637e8ec18e7247d275dc0c7018a1a2a0cbc2c90606065c9964eb9859207dc14e82869d6f04540af43cb85ce0f2a75ac32910153ace140865d22a90ae615c81ad06bd3ac61e0921c9d5b17642fc4eab8c323a9e36088548c0f181c34b4ea389e615ba750c65d0e613a76325872a9d3317dc74ac77d10d13a4e39b872a88531944358441f883e008c2144e9180b23a3e1fd84209d1b47d4365857c9d131d341a84e8783a21742741c3b5073d3a06045808f054d39e6123835e9cc31cfc19286a89cbf1d042e64d5d81ee217a683c73d0e5533fe39e84cf0ba9332e19783b906d52e7e36b857d08da017c1fe84209737163490d4b9983ca173a545c7f9065209a2512c58d0add282e2f28398940f1c140a9852a93f7021422d49f591161c3a4efc5e90bce00e231bc091011e18da4d9d27307b526be0f480d2854f0bf41534959935e162c4ef494f8bca15f24a6c33107412396048808f1131229e4468868913f2234387489b894a135406948998bb618e244bc2e707a5223e034881d25aa490c96d800f01b11d6e218875b00f10c3607c830c910f17ac1cc4885a132185484645a78b4e220e2798484910317ac34542098dba082401c85e7049921f627985a1090920b6326882c8fdf0a740fb87ee90f701649414871811a01a416b81c72489095e2f9825690df0b84195486d940e16144d9486b8c8e16f2432c05910c70ffc210485fa3ba173242dc1f526c6494c12a485980aa4a0a3b8c5c703e1131e3b886bd098d214e90083d890a31794236446ba48611aa351c6a50d461caa427c5d90bf5212e07b84d909b61a8c2e548498756194c16147c183ee0a1c3e0822890831a3434588398bd6131241ac67b01a520ce086815e8c0f1d7c303483185de476a416c5e5098920a62f58628904b192c26240a181420662410c3310735207e1a887e110120f6215bc2b9056e1caa40dc76d0c82076a40cc14924f61e2240bc75524c12056284812a902304ac407c0af0b71053e1b0814e900b494c23547ff8ffe05940b990f090072b9c03c47ffa14605b486147fd8dc61b7c1ca42bf8c9e0af215dc2bf0e520aea3f7c2c926020a1a3f4c0ed25051f4e07884da8f9f4eec03c47cd8ea20f6a1ffc3ff07fa1b723e3c1c90ea91f163f587de8f831dac3e447b381b6011415187b28f7f03e426c47bd80b604da04dc0db059601140fa82a304aa1eec97b809a8f734b2421847b78392496a005c09100151ece045929a80e7022c03947b180d248fa3d7c6ed262d1ea616c92848f4b013c09b47a1838a4c823cfc06b25111e5e2c689f48f2b0b5c9e64791837e4d823c7c2d125951e3600391ce8f0f112c8f0407980ca01e203ac06500e901ee032807a80ef019403b425580d2095204fc08b013d0a1e0478286833302340cc443180d610c204dc08b013510be035842e886b01ac21a414980ce05220a6c067029911a60488468813b022c04e4289811e0a220cec6df03391e1644788808f07223c4314781911e21023bfc88f0fdd1df644788588ef7226c3e745a9910e16a23bac88710911dae44387b28eb3221c3c64755912e4df22bfc8970afd1d46408880e8e9f20443fe474d90221fa23a5c85310711d2643d886a8e8f21ec432474590f62082389c87b10b5181644f86048d83227c42f44f1900a13c235ec8051061192642888708c8f21443db45f190de17c2322c86f109d190e437884a8c8321bc3d7459991321662306c8991029182e44c87b08c13221435e460791061af2302c87d0d7913c641a84f08be320cc27840198eb200622dec755003116e63a880188b531d3400c45998e9200622bfc745003111ae034846a8527025c1494477813211da2bec6e10c0d0d7e371835e88f3026423c447d813211f22bdc7150c85099e03882668533025c14c4291812e0a4214ac097052915e604b91bc852f025c14b456f8e2e15ea262c7150c8d126e38b857c89331c5c2bf44858e2e15e20aec06f02b9057e037815e810f01b4043415b80de056a0acc06f02b111b6370860488cf1b8430644658dc21822231c6e10c1510ce38a864487871c5432443998e2a190205ec45d01790dce0c0934086431bec907430b80e246a2184c0071d590bc60038eaa85bf001c75142db800e3a82169c0071d390b1e0038e948563001c7484285800e3a1a136c0071d11096e0038e9884af17c401c415780de055a0ecc87b0fa506861d182bc833b1bf4389419b859a03941eb8302832f4a643e34195811a071c1cc810505ae07f414487cd10a21e9c0cb41838b5616b4279857e82974ba43d2412990a2200a07ec805105102f668380148143225c3cf40738596036c91b829f24f1005605e8015246a001c0398ea31f663e7c787827104ee4f540338f751ec60d940fa82550f8221443bc80a1034a) (ReplayFast.packedGroup 6 0x171480690448b8b110c82743e1a0ba46fc806418b817a033c061818b07d207c442585cc840341c410090bd22aa430c220844307c2467421b843d08863f1c2e28007231e108c39581af00de09cc89a911f21ee00fc40dc0df02d206fc40d8074a38b07f43d843e1840242f48aa90c3088647140d7807100de447c8a390f722d2037c0b481bf0f220b2c9ed836107c245f28e5c21f06ae47267a485fca38b10dc21e84431f8e17148e291c29f8f43ec7e351c5888610f400384370e56108c8c751c3888646fe220919ca187455480690c323291d5e1688756a187455422490bd232e171c2e28007086e445c8c38fd9237e108c39590c307c245d2861c06f21de06fc0b480df00e2430c8a14423819e030c21184daa37f01bc87781bf02d2037c0389143019e030c1b0879122c6136c03790ef00e2450c350919905b21e628dec96705fa279a2e2d1bd201a17148cb51bd8882110c8d085c5233946a644e8caca34b108481e5155a0ba43c48a247d78c161f5a8a2c06d2087412c21d9042a283194c3954e9f80da3aa474f843b1d351306067806f098144f603680bd058d44ae376911da60a47ea477c9ff12da0bf447750fb8056006c3708424817b033c036802b281602f416f49d79352265420889d6a1eb206c9b150bda0e20e44509806d139e153482990710722284c4e7854d217a10dc015801b084210f48c750bda0e20e4450989cf0a9a465285dc88b0fc247ea806d19308964652100c06d0402403421b90bf0892436485d500b8a6a2302100c437040210f4221802b0036108485e420180da080421d900b21e310dc86cc02b00361082100c06d201d07fe10081ff0c0943563028888a1a705ac28b88c6a16707440c850718b6241c2851c73f238141c6859839120e2428c21b806d1fc64132867c5e30af9431e36b86cb0a59430e16b93daa16741c48598437019e030c26c9192a167110c21b80cf018641c426c919c8c571f841ab46278c561b2c313509f886e3f8a838d09f089641c48ca50a582d24292854c6e70e5d427e1c8909f2147154c2a389eca13f41c40369046a10707d47e05071888210fc82ec06d20a5108e015801b0ca2108a7bcc09107ea3de42345039876a486a817c3f508d140a6013922087c303341f083d0a03b1f841a850018bb217da3adc21f0bf9001600b80050eb53ffe328846c9feb19543954ff380da116240fc32f103d3fc67448eac9fcf01b482a8615208d3f869b3830687233f9c1c843e580e201bc036902d21a605a48854391871e01c47f0914500de43d41c883e5019a030c1c981f1223a05a41c088b106ca0f448bd4fe19fc201bc87d4fe1871e0e4428b83e502da0e4c1c0807122820334458836507a245ca1f2c06f00da414480e851720910e460378529019a01b44f98ff11fe641441c8896d07ca231c1c183d11fc224ba1f2c0c300da05840eb81f120510e46037806d203a0e441be88c7125e05ac7f083e520513fce1c78ff2910318a4440862a9fe701bc29489f3019a25b47f98ff5118e0e0c1e8892f077243927fac0c300de05840eb81f1219d3fce037852912da27cc061839303e2231c0eb816d22393fc60378529019a01c40369145205e43540b688c707220e0c4b683d1125e0ee489e4fed8dde3fa633191ea9fcf033c03785ad0b561bf4279852c9fc7033c06184d89fc301bc036901d06ca40e27efd14b232e18548d24fdd8b0e27727edc3b924123f5e1ec8fd58ea222a27e8c7e106a53f3e4c388b703ae25827e6c8c91f93161c4604fc58bc618a27e0c2cb0f611e7e3cf80d8838f07140e392029f7b045c08881b49f7307d47dbc2d901b1200e2618803105d013602680eb010d3ed634085eb0c453ece06380c50d1d1abe1fd84768ae715cc91046ab8d561c843574fb183ae26cc3884faf99e2162c6704fad8b9a3bb48db4fa9875606dc0dd810f244118ee255863b080611e27d2cfa30b0a160c6e74fa39c3a3e862c58de69f3f064c1ce4f9d9116215c2fb4f9b8bb6177c6fa4f998dd21c2a7cbc7050db93e463a091e29f1f104c7c5c5db0bed3e1e20885f69f0b1c5480282ef0d0d216639481b710b206d27c0c5e308d93a3e2be846d00be3a3a7bfc5e5051a15ea7bdc7050a4d3a662ed8e990c653dde32d85df0c653dd620d841d007111fe00f847e9ee70ee41ed48398132025c41c4f7185e61a5a7b7c77d10ed3db62ed85f91d133a2442e4f6b8126025c32a824705853da611c82ba9eb7032c0648099012e1b2c37d8f5a9ecb12e434a4f638132025424d4f61a3621cc27afc6510e553d6e26283c30c961a327abc6590e613d5633c86a89ea71f841344f4f8aa2049490b4f4b8bf23d2638987e49e8f024c04a81b89e6b0e9404980951e693d161e091b49e87422c15091309e830a8414e90829e7f222c3f0931c9e7b41c414f912a9e73176c2fc4f3583d606da799c2810c693cc637c91f89e570e94049802d003a02541c68385026e06e241dc74d10753ca63af86949e4f194c1604f218e921fea78bc36b1e2e1c3278dc6ed1e353c7e3fb87ec9e3b47c44514f1b86d61c3c78bc76311293c5604c809509e61262785c02d1e16055a787c093012a07940db4f0d8dda0cdc1d792029e17024c04a8185030206ca109c7851145084610882130db93c2604782c9192d3c161d5923a9e070b5c0e792da9e03)) (q (ReplayFast.packedGroup 6 0x405e37490171eed47c68e191e5a186228a6dac5490a9a36d28f1c6d70d96149a8f0d1ff0e61477e3319224a3b704e429451d789561a2a8e9c88b0e21473e43388750d29470e37786630e5d458e8b18e38a37f1bf429351a584ee09e416251638cc638ca6dec65d0cd236f2735c65d0cd239aa8aac65d0cd238d28a2c65d0cd2309a8a1c53d0aa6364a8a0c62b111544f627b86dc9d2b176c74a8f8e9d271b7c74950fb8e7a174a878c6bf0e550c7618e82c49d2b3a5431c489d913a1c3a875c42b0c2d36fe1da8cf88f0f1e1c6df50d58cba489285dd0bb235d434e3a488a50e61430e4468caca183198c78050bf8006240a85ec23d08cd427e2a385491b7141262098ef09fa708f42be4fb1800626027bfc0850321083610682e505313d062a385490a6636b279ec53d15713cee32e8f449e5f0f0498d8f2da6321cc2792c2e90d153c8e2a3854917dd200e07188029e23155c7d84eb18de63ac2039c06900e502ee37780ba9e073d0479e42b987560ae274fc0691e05281606f8a048f2f12942d647938dd63f4a04fc045013d1a8e03487928b8b171474f446983ca1742184c73d1e210b7e09c879685b7123c23442b18c9e3dfa142c3b9241109b604680911e5e3cb40478f25266e3c8c9cf8f3b0da21b24824414f80521c540668299004e488c943806f00da0a14136810505b600ac38b80cf28120b7c24b913d00e20ac416586a3061216bc28781c5002a497491e814f07a5282e3268a0a9ed70e9c7b5457985ca15e2838c2790d55417630a8004a0a30234047894ca09f12b417480d2a09318543168958a053087c1545025911a1c32810c58b12114066484858b121d405e453870ea01b1b64314500b8bca19342be50078d363b8c3884fe381c200123cfc29d03350016002879e9fa714dc27185228f0f198c32e8dba8ae715cc827878720a515ce8e1900c823304642b9414da4ae05327e3c1f505ae09527dbc6dd07fe3e762f780388ecb1b9c3b2446987e212042344293841a0a4a784c1190aee4882776c4a90aea16aa755c115253d1a1e1d5873d2281081610282668d0b1a1406886869427198c39888a30efe1e0c1b486b90c3127ce2ec8ead0cc63aaa4f8c60b0f75275e0468105038a1d4a29fc5390a7e1514714499b8dd217647ce870c9193435438647618c2a3eda001c0030ec201bc4648443087a43c487548c980de01b421b901b0876436480b48bb8eee1dac11447658eca1cba260c7bb01b1108e33c862687c306fc0728eca87234cb49a48f08800743c400185c50ec1000e3b083e1087610fc036800321e240fa001c00307c2059c3b08517084613040f2839113e6154c455c39314050e4603785290b1a0e4445585470a9a284a260c06f118e14a42c685c71191108e0b38517023a10dc037806d0322231c294858d098223242d0914521f6108c81488ba919323241c8855311b522ee08e81b287c3000c08e843700de01b41f0899b032243644609041081e22ea4cdc06d0ec2266c826843921e241024cdc437019e030c3b083e109b201b42e38eed20a214740f288c687c301b43b08003086e030c0b08163204e43c48208439209a266c0f885c71dda414428e83e0933707ac7f144238846033c061801b09b2136c7828d068ec343c474f876090330bf41ef479984e615f23c6c1b10e551d8603680030ec21e348234793811e07f42cc478d886e1e34015801b00da14248d2478d80da01bc80c8167023a266c3c690070f2640840d288188f2710dc036806f2032059c07f81c502921e4c928812b00921e6240cc19111811e36036806f203203fc8149021038a20643c6499b80de2714294858d0b420e44455c9cf0aa627b23b0c06d086e1d848229047088a1e6686c903c8f1b010c0954761800601b403790190ec21e348128163023a1e34036806f208e0644805478d80da01bc80c85c720921454823476180da01bc80c90470a2a14ec2a0839114251b4e21b89d68d471634067806f00da00ac01386d30d921c5c142940b244614c428e878d13e10f9e771869487c32714207899a86cf0d943c8409f8546027a100c1f504a902f614091aa8177198c30b40758ec21c42031c66307723c02003c6eb0e1d000e1f0806f0176018c22190f7086e080405e80bb000e427c031843d088601d47e3858d1dda463c862916908461a8c00185cb02d2447a03ac071228d018e038914300de43bc05e9163040202ec84f80070b1a10dc031816d02d242fc7e991150d4601d42e54063859602ec0708201039a427c2c68eed0f324f6c1b0836706c6018c28a88c707260e2450192151221018e0038437217e3f4c8b886a300c61cac03ac4231d3d018e066874107a1000e24e8063039a147445580e105961d547658767000601d205dd09f00da414c100858d07ce1a8c776843700da451487d842320e202ec39585cb0e724172838c06d20951a8e39181af0ba10f9e036901083171d0439583e70ba102f603680bd202202f48608443218902f610080bd07c21c8c2c68437019e030c0d785d109b102f61f0820103161c7c05e8437019e030c35184daa0bb0804037806d0a26280c815901f195a434c445838906fe1f8448891fb125d3a7e8c384492329062e21b818b21f63a7c425c5c51fa611247e145c5887a110c8c7418b8b1a10dc0c585d11fc60f8603683e10f0e) (q (ReplayFast.packedGroup 6 0x1bcc64453ef9faa1cc29f5c3b90f9a487296fc6fb1d81387e06385ae9bd337a42c192de9bd337a470f50fb8b1a43ea9f4c4131b214f9e2038456a7cb14f470553e398ea162c63253e19626160c58853dd8b0e162462f53db8e021b747cec5ed1f394dee2f7937a9087210c29053d9a3ca4d127dbc7011f6d2276373889c913f0b34074923284ff09fc44f88a29dd714f42a48b649d133a2477553d7845e08fc01c53d58bda18a29e9c2ef05d6189a9e8c32f0de61e127b0cf611c414f3e2c38dc887230b241c849f58dda27d28dcc70b23723ce29e6c5510a6e2b229e5c589154d3d862c58dea90e73d84439529f8772197494f53c982fa19142cf4fd785fa3f5a9e3c65d21a54f16197812506a54ede10f93b6a787064c0da536f85fa4dba9e0c5810b0e2d9a9dfc28523fe4a2a9dec6f10de62eba869d0d32777176c31a4f6d843e3db29d5d3ab07b1481e90393b99d6a0d4a6e4c5891b914ede1978ff0a76b31dc55f81431c154ece32b872aa75f06d40db93ad80aa04da6d2c6eb1b494c5e98b8e248aab15546d053ab8ebe20329d4c24108c94e9e32e9338849704d4125835ea74b1fa49d1c05903714e867ba846ca73f197490e539d85fa1a5a9cdc41d08c94e6617d82f502f937c62c58df0a72f198c34b5395824a0d5a9c9c12515594e362c3858917e14e2e603858b17ed37ce9c38df2a7131974379872ea70f161c2c48dd09be738a42c58df2a70b12a423c53838b1237329c0c65d26ff0bf499c537d8bc6496a9bdc25f0c514de6197836aa6ef1c0c31453758ca2433a9b9c6590b1a42a29b8c65108cd4dbe0eb83de8fd306d43f481b8a6db197434a4ddf804200dc2104dc59bbe37129b5cd810b12365a9b4c24308cd4d8e9b18f40a6cf15242a68551153d3b9e773870c9917160c2c38c8aa6cb1bcc39853638a96153c6db4a138de6284a9b0cc9b0a8e317203ac0750a193c8e19786ed06d1308e9b08d4097df3c8c5f78c230a8e3042791d3631e46154c5f2536397d2153460353618aa6347a8a1cc750a9a316a7a0cadd154a151c5634da58bbe196c95848b7800622da29dcda51e82450c29d4da5a6c636949b053639c1238a42a08d969b4b14dc2a68da4a6c336dc29a8e448a77384c29d8da0a6bf17a41188462930f000c4bd8589130d4d762549346a6b7177c32d8634a6af18a431182630d1530669ab8c18a6b34a0c0dd53578b1216045fa535581de21ea926c0c103e249329a9c1e1037603ac0c853518dda1bac623534f836a06e407681f0a69b0bf41ec47ab82561eac0ed534787f611e29a2c65d21514d0e97a8478a6831c0c13285e30c494cfe3288e92a6773f5c3984f29912212e479453399dca32b299bc6630d290f9e25f83e719594cd690e83b91fad2e065c0858516b14cce201846ca66312c422a5329843e4076373901ca6470fec23e481f85fa087c40f501d995a46ec44586b920394c8610f8ef10eb61ad4744531f82ae14c272bce57262f16242c08de49caf395c2c28deea62b16246c64de18b1216046f05313877209fa60ccbf70b0a30626acd3131a6216146ac53138b02162469753119bd6161472a530fa3721c2a985c5e9046215f27c0c6511f014c262ef92b0a6071c0436e530184be17bc10a52ff9e960d5a97ec4a309561aaa97dc3b925f617042d983db1faa482297dc3b9235e490c44485b725f346c490452f58ca2480a979c669250a490478052898ca24a22978cc730b0231d2977cc5f0b0a31ca3aec75d0e194b2632892c8a5d734fc974c5851a554b9e70c85851b954b9670b85851b914b8e1dc881e9ddf3bbc7c552df8b0a37426e2cdc50b0a16046e34dc59b8a162470a52d9980a16145f84d638b06358a96bc5830b163782969c5831cb54b4693792cea59b160c2c58de4a597160c2c38e56a583160c96052c9a40611f2962c6690dde1cba4fac32f10fe27d2960c58b17e9377e2c1858b0b0e377a95fc6bf0d86188a95ec4cf0d554aee2c58b6296b7162c5ad52b98b162eaa95bc5930e5d4ad62c58bf8a56310ac2a092b10e1d4ace3608888a56322443a38616a55f087c955c5d90dd246ea954c32f0dee1812953c5df0cd243aa952cf4906ad4a8e99d86b0a53f3f5c90e529da68e1ac2907c6fd241d4a6e2798f7aa4d3178c3819268a53303fc1f05295843e255e4ab91aea52715348d743ed864e0fb2948c6e90e194a3e17986aaa51b087c945c32f06a14a2639b86a69c8714dc2a48e42a50f087c1ab52858bbe19a43195281899e1a9a93fc76b044943ee0e890faa4fb12ac0695279894248c293bc31b057949c617982bca4df128c2e6526984ca18a2933c31b24ad49960c98ea28d5b128c25586aca4c3128c23c525f899e48aa92ec31b0d61496e3808622a4b319a478047cd8f9a22a292bc23d057949561dc8c72a4a7000c4c34957865e255a316c6fb0c5949461348353065e30da925c7010c5945068a0870ea4931fe444fc6e7113d1df6434877d1f15491e1d78edea48b000c4c8496180062582921c3b91dbd48fe001898ca47b00cc01a829901a2502291bc035004604da1aac32f06a948be36f87390e5548b627a8038a4571cf42e6522982a614a2913c31b05894876379921787721cc2909c7010a4d23262ef86e9119147f68fe8820a4170ed465691f71041481613492131959480e20183fb08d9) (ReplayFast.packedGroup 6 0x253ca568723173e1b8499583cd002a479c118834b0dba371497e87070a4a1b9410b826b04ee0e549b58fb326a604746f991411de64e34610536ba8ea4daa0f0c6e10ca24cac867857d0da21b6436585e90bca218ca56805900a60174391827b03760e5413381e101a20bb4a70532b874a1cfca3c86b103ce03c499546a584e61a922d3c5a701a51a96a448327062619445cf86e1219e15f436886d90d96218c02986a50c761a7ca7284851b891a966e292530d4a4dae2b98d87a6d6161c2c58d86a4a753943538485094613624b0d0bf12c24914001892124a60ee49df832f12ae16ec3f153618fc24e5262dcc5b26c108d62f482350af953be33c867f05311ef60dd81b7021e1ef2a39d45d0f7e51caa76d45d28b153ae02e8136a9d30d2491054e79e2a526401c54e5a8ea1a9c256868ea9c71cf40f2932aa9c3136435554df8bd24532a6ec4f5080909660968258a9830ea40dd81b7025e53028f0c3b523c24c72a6dc2811d05536602e81ab08420ff424c54d78b4253540d385d0a85750ac29b854d1a4153562d08ea2a9a7160c9745495a92a0052a68cb25299f162c59154cd9786162c5e054cb853a0f62a64cbd30b162f42a63d4c719f6161466c54c78b02162466b54c58cf215eaa61c29d104144f6380913ca983025401c54bf8af2189a4a7d483129d4bd639181baa29b19442be5127826201826b1cd631a9541e67d986aa9e073c0c8a690790546449a866c09921994b2696492f5270a4bf63288b9f090a4bf49a154b98e2e52e2a5ec3b9076a2c22a5dc3b5073952e6a3b8f96a96f2f4c2c18bd6a96b161c2c48d2aa89f1b3431442dd833e513a14ac2dd05293e5e2798f96a6574cac39554b385ba0b8c2bd54b19d1e282aa44d489129d52be140839aa95b51e47d986a8a9570eb48da54a9840e0a5aa53c11502ad522632885e51d1e520a995d32b036d43361fd8038a15b42b4666854d19d142b62a49488a14b16348d4501b88fa179c1fd8462929f19444a7500fa03642b4852900e829303fc0a4501ba94e406c0b790cca94f058c0b29026a2870b9c14c4401880211da62dd1430aa6316a3f1c7e306a152963fb887f0ada0e72a0ac6f12829528e177868e8f23447c829916921ee1e448a35493a9262dcaa50c6f31995527e294853aa93b0ed41ed54838bca194450584c5040e520a889d13b22ba40dc889879121c5526e23a8a0aa93313ec0cf9497270a1262a4bc4850ade11e40cf820a8f8b4a2c3e28ccaa92b1ab49674c5b98b2316c2a48c5ca8f31ac4a3c86a8a927352c6798e3b182252461409456a8cb1c0ca3b86dc9e8351947a0548f876a30aaa46c3b51875522e32882972906282aa44c553199144be8ae912f053a4542a43cd4b076a33caa42cce7076a34faa41c4c50cfa0a42a40c57d0db2179c2f4835f28ff04bc01c547d969615245a2547b86860d1401c5477868e51da2a3cb511722151c5b9415182a20642a3cc4a709b151de1a48038a8eb129426c54738d1e1aaaa38c73d1a0e1aa490f8014953f2a7c54d85571b2d2a7e2a88549153d51be2d684ad094a1aaa9b1cce3263a30027a0ccc5078231522aad3631e821554714532fa65e0052a11cc510cd2313a54bd423152d48462748597242151b691081b898630ed41dc8c30a6c34d8463f4d298a9230ba611cc231a52352c2a38d6a9847308c2a685491a49518e90e94630e61113625c844ca8d70ed41cd546983ea21c2a33ccb507823112a32c3b928c70ed461f546199721614659545f8efe228a088c11102261b729f8c6e727e1517606381f0a8b707840695459a44206caa2bd31d076a47f2a2ac331065e30d27e9c5e50c9e3f4aa29cf3f195951461da90c09f5326bc06980a31f51513e27d856ea89b0ed48da544b974e0f045de51e5a3ca42a2a21c64f0e2a3e4229ad44b2886153c29a8a88a89734f468f8543150d2a5e54b8d4aa893079467f5423a84614dca1185511511511e29b85450b0a2a9aa22c58d0b99510e54185391a41510600d802b00da50fe213845695ab160c56a543183a2175297fc21f25fd509ea1885370aa22b3aa12c5451589508e69e8545150d36b6a139424954b508c552854f0a7236b26abce3d15e214e47294a979aae14e454b543d877246d2a1dc8571f1550e6529855917c950dea1b854d0aa228e2a1bcb450ab228f2550d4370a9a154455054379b3a156456154358a9a156455c53ff805a4ffaa19d4330a6e154451f543396ca151451e54319c1e1514561542fa85a153429b8b46a85b2d942a08b449b5350b42a685371b5150b66ce85411c1d50ae68f85411a79368ea15854d0a6e368aa15ce070a823652a13d427159e14d455054299d6e0642a13c54f0a7236a2a12ce0f1586150c6ce54239c262b1c2a18da0954b2a9429a8ad2a8432dcc5bf8539149947268e48350a83f050c58e541d82ae14b25a4cb430b0a2d225f3cbe70b0a2f8aa0dc5db1f0d23a600188e8a83306eca0bc0f110f550563778e4c8c73117431c541383ca1752a08c5db0c65503e13b8190a81b160c2c58c62a81338742c28dcea80b0ee41ec54038cba3b9490653e9882a4fa2606c58b18194b6696092d8a7ff007409b8f46a7f7228c90e50eb8cb643aa9fcc6f327eb0ee49fa53f78b163812774ce1b0b063ba270dcde50b16386a9fac65d27e70bf499d53f18de2)))) (q (q (ReplayFast.packedGroup 6 0x1e2102c2ed0409538e0f58394a9c3020c22c54d98b0e2d4aa69c7210af909fe29e827ea98b16347ed54b78dae15bc24c84032709084e1098732948752dc521854914792e465b98b910a962932a5bc5570aa22da2a10d433284152b62cf819924d62132a4fc6631e89524e25c84111edf1a547b785f6a9231974777941109021a52a44c265290b1c0ca3ac5eb0c491ab6356867b0731227e24981cf113d51ce3a388a4a8df11d42425461839e0f14a2c545da1824bb4756545981d2124c91950798bb61c4c3a490790bf1511e32e94ab07d60bcc99c541787460c7c39f83eaa39f473c31947c58de61f127f1c2cb1fc550566b285871a853c763798f1d24114e3e186852680cb01949c7442f892e0fd4217540f8b76070c50253b987de10ec28484189e4b18fc79253958bca15ea97ed2fd10114dae070807887630ec41ec4fb7875a3eda9b1c0710c4d4d4e8ff82689f3f0cdc7cf532f84a618624b6c96d077224ba995c49f03ea1d8297ec7f725930cc41ce529d8c2a1d92929c193263526564d285870b12265287fc58713493b8e771870ca1eb058c1ed502b82ca058c81550c786621812861c49d1d3d42ae19b83af06d141e69dd821704fa0af24e7c6530e7e0c7c35449a5934a162c4e74fb780e201bc38193770db20dd27d9c2110531051e0fa81471f8d27ce37789f29f03192ca62424b8752092a7bdc6552179027e06d809e88d31ce423442358caa08d20e3c1bd038d1ede04687b68f73037c87a47618c2a1ee43b04dad809e021a6d1c46d26163dd262dcc7b0b1631aa610c3a70e552fbe02e842094ab03e498649b393661c324d0c2e32761261e9dc949c92c34a74353431d81460c72039c6e10ca201cc1d482410afa0e141c486d10db2341c125924d130e52024a7c3b52675219604a80990931217e2e2905282ab055486347bf82aa14b20c1c0950132060c7b147918aca486a38ec3130cfa1aaa039c6510dc201cc1d5823d0636119c2be82c50da21b6436588648c03534c697858b1a7d14962c1858b13410826233857d0bce10820f0c3b5177d035612e821480e719443708b9f291203549af93691f02119c2368297042e1b4436c86cb0bce149438e81e106c2217c300873d0d521ac432c84cd0d1e528c06480cd04c20dd4104837f021a52640aa811500e62a946d194470f7e2ae42ac8d9280e701cc8b44601a912194406a93691f02149442f86e108ce11b4368871d295a1c8c3c8860082a7054c86346018c021ef4062947290bf4a0c91d90788f23194406a8f810a4a52243708b9f26be4da4233846d0bce0dfc0f0c6d10e3a1b2c36c821703c21cf435486b1099a48ec34780c9019a08241ca81e5025a06cc08a940e8e3b0e9439f8d072959149632880d504e6119a105d0c3101507864b08dc52932525ca73820b0b5903568f3852501aa01741bf813681ab078432886e129120354964873d0d621334354852524d2528c00a8d07074a1a3c13094170cb2479c5cf837f014e09ec10b87910e3a069c2e384991ef636b45528535286e368ca2387bf1806524467247bf8aa2153454e471d83661744910858d0b421c723c8c0d50a4a52240f0873d0ca21ac426686a924d21a3c1308659282e01f4a5186e12592005468383a506fe029c13d821706c22e7c3c881d1034e12643df807380e637a43b2920d244a159444594850fc2162c960931d19ad01ce882906b21fe42ac02180728f230354292948903c21cf432886b1099a1aa4934868f04c2505c1bf80a706c2479c0d9922125fa16840ac87908e3b1c7437394148e3b1cbc45088a30fc2223465694930b164d8a292c1e10e7a194406a86b1282e479c29294eb0e0e0e5238cc6210db91c1e1d281eb037514960f0873d0ca20354358941709aa1334354865929124b248f38b9f0dc2538c0f2871d0ba21634292805d29b2108401b85e706961b74372872f114622346568de88a4b079439e85d10dc21944a71871d21b2479c0d980952442034c2d0867f0a491a962c685d08a4b1c1c0af819104ee01fc2be86d910c5035686c81e123ce0c94193852510f61a941bf871d29d60c4c193873d0ca21b8406a82730afa1b643658863003a1c623dfcde9241a222c44a87e10ea20f7ca5b931d28c11a9639e86510dc21cac3688e8f265d1496193887b0626078439e91e70ca214941218421006200ac35294eb01aa1c664d784cd10bd03562ea85d101aa06ca352c73d03ca175444d85d08d3f0ed452a4525864e21ec19281e10e7a479c32886e10afa1b4436c86cb1a0e218c029805d072a07940d9942903ca535ca2c41e1a3ce52243288b9f03c249a429294ad0e461a940638fb30d56505c3df869f0f7a06dc91092fd28de1c140a9852c8d4b19440f092690a4a5224a5687230dc24cac43d869f06fe180234fc65124d252b439187190dc24cac2be86d90d96218c029805d04f606ec1bf826128e514960f09269064e522443d82730a4918060f887bc8a4b0c4c193832523ce19445cf86e10afa1b4436c86cb10c6007400d805d06fe149434f868f0c76539424294ec8a4b034ca76945d25ea494a0f0d1e70ca22e7c37086a526560f340f0821704861804118896108423a3c1a58031129e005436e86e517de14947db946f25fa37125f7cbef1846316c9df87c50b1a04e4a4f45258ca21a940f086011d1e) (q (ReplayFast.packedGroup 6 0x155c2ac8c0717ca35747858c0f07ee302a00cc01900924f2c00c85570dbe4e1c00cc09b0032012470486df1c522af42ac8a9f1e16388c091811f2522222c3708e211b8e176436f8e290dd227344e8899b2376102c1a7821b0b7221fc2c285f0813754e44e240198092006404d8a9b0dc22afc553841f08223f2a04dc049023a1b7c0b3817102e6142404d804d1d0a13c41bc8371290e3a5a04dc6df0dc61c1c04d8361072914260b98167009204742ac86e7195a22243f585090e0e026c6658d1e8a130134757409b9d5e09e413b82711f4e3d9c76b809b1ef913c636f86e329c63a2a00cc0492a6e1b7c6ae801915722b1c5628f0b15820fde7d58cac8033012436186df0dc605c40b9811f02460fdc00c8e0d1ea23abc0f5827126ee0e5200cc0490dbe384c3708e0b265250cc94888950ea20064179831707be2a5a00cc6e11c161b7c709929111161fdc955821b069e085c4cd85d90dd201249949433138e270c3938725057a09f46e1840b003233944a6887f0ad213c220cd54303d214221fbc0491e16059ca9b8d5d086e1b84393871f0eea0fdc3738cad11121fac20c8e2b18f24ca4197836b19962db41d68d45062e2eda20cccad111246c4370871f083238bc63b91c300c616346a1855b83d6174220cccad0246047c2ec8fab13ca27a420c43f78246047c37086df13de38c471e855b1c6e31fc4f5884507ee15fc10d825113e50fde2ec86ef0cc621842fb88550d824aa41fb86168eeb0124a9b8d5d0dbe3c2c091811f02e210dc370881313de38c471e855b1c6e27ac33188470eea1bbc2ec89db0b3221842fb837910aa21746a591b10d821d448f783db2386185c861861890c3176437783ef07e602ec430885710fe0d3c75649db8dbe1b8471883332a91204e0248f0b2a6e35743708cad102638ac7d58e2e90270124a9b8d5d1e16048c08f84370d861c9c39293291f5225645b689db0832176c719901d042e204c2bd82bd098a12ac297481384fa0a346769543241607ac6a24419995a222c42b88890dce17dc8dd834f043618141f9857f0032204c278858508313ea66568fab16e232b444491b10d861afc39286c50a4e16342d285a123ca4b1432c8e390af60a347d44fab911246c435f86c52386163429346439f0e2a9a306d24f0bed142638f8fad01a5052620f8fca80ff0fec2134049871a01240a4807f0a121b8421283fb02c209e40c78271030e3f647f28fa71ea23df478c8091092e0b2c94c45098a1215767e5843b1fb114267e58049029214246c986bf0d8a061c296407b85b20b2c7d5404982923abcaa3804902c2171403d87690eda1834321855ca7730b2c06c455d9f963f64284855d2771503e24884c280931b8401e80491d3505260a4940eaa93086c7f855338a0e38822aec5890ab9503e0b08437010a3abc01e807b0eda19043b39263023a503ca99953b1fb2115c21795491fc954ce08e9532a81f3ff4a078f50830b176495441498d7e1b140a481850a595526370872707f61abc21385752745052636f86e10dc6141c69e8e131c16300c80e8047029149ee07b82c482931b7c70981d1010a10dc0b08eaf00f60dfc0c2876718e23c6493d9545076e0522aa3c6e1083d551637689b2a71f54e435f86c5271d54be38f87252a721afc362952e9d37107c74d4fad8b4a3eb2aa1d5390e3e46dc2ea55419c46155c560553f8a92154456c543f8a92154456d4f0baa721b8436186bf0d8a188c314852d0a4e099417684ad02ae3c2c00f803501a6020ca1f553d8b12372a6e4cdc91c4154ee35f86c50a4e129422c5537823a54daa9cc6bf0d8a01bc29655378e4e3d1aa9ac727037554ce726819106fe3ada6aec71f0e4a35724d0c9a10d4d357626783091aba33faa98c551159554be8ee85268cff19fc52a552d81e203ac22c41ed8e3e13440f685d4aa571c0c1ba552986620a041d055278c9e54962f5857a9dcf177c32d8ee6aa470ebc8d583d924e309f4938552185e641e29e6d3cd1579547e11e951d8caa15f24d0c4ad1341546e32886a6aa3309ec04283948f1b1b843c6865510f5545e1eb82cd0f65545638b872a90871bc442187328f5703fc0df87aaaa271b9c77755119f1e1534987550f87820cdc1cd550d8cba18d23edc4ad0fb53e062f58f80aa17025c1748a54aa1306cc78281b49c9b1c9c0da4aeb9c9a2bac29c8e36aa0f1c049bd93d50071417665f83c1189d127e24f905caa0b035c03c550385d20a625e4d1ab075e2f22a80c77f0f020dac35d8522a1b73f547b94ee38b9a03e42e84dbf9b7e3552414c68b10521a323b0c49f07de10ec3b04a1f893e1d8248ccee30d3522ee50f8901043e246204fc045054622ec04f47798c8e1de23edc2ef0d1507760ee86410fb5404e809817502d2436a809d01302d640d2a7fc105033110c61d281b687eb0fd424b8430a68f128c9a3541f88ba12121cec3370739418e047808d20c5065e0fb829d032d130616884c096ff2934a0f8b7ea9fb023c164829d2465029e05385d4a9f7195423654f98756193c91754f78e72175208ac11502b1005e00880170f6153d609d94aca72b19349ca46a380ce01a41b642db8d2a0b6ca0844c18d4613020d0c653034153ce39486b0a52f4a5c2d484eb029153c6086815aa9db04947e8526f8b4649bc24254e583a233fa7f0c0e11fc2) (ReplayFast.packedGroup 6 0x4f52792c4ab1e49204e38a881290a3193442850458116418a820c3a9290140fe37592b093af019c4eb503d803e52627cbc72329ad2a9638b8f96953b2a745524ff18caa499a07ac18d01e9112e2259041088610fc21d903e88973fc42258449088a4112225d183089640f27f8cff1230949cea4e92732ac1562e258869aab130ebcac155878efe0da293ec14324f9561675f839a9ebf1b847af4623875620b2176c5e31f8a188c1769580ab070cdc7984fd58de20ed49938fd50e650e0e0ac838302bd3b96772870cab0312b434553c3823a4f0aabfc6632369411e21c9046aafb1ef4162557ba4fe1ddaabcc6630dde21ca0a0c141027a1d4a7fac6e11fe955de3298f90a32342ac3c791aa981b49cca4e4bfd981a2ff2823c5d90c2d3fc682391909dc73b8c26d85cc9cfb087c7f84e7b9cf639f43348e7e9cf719743318e7aaaeb1eec97b80beaae7177c3348618aae3070c0e0889c8b4f169c23980d2aadf17ac2f7829880fb194c11e9375201601f493354738bb2470ca3980baa86b13141cc82e90d1921ce43986949edf198c7b74a9d953a1504a1a4a9d953a15142a88d92953b2a6c29b8a9c934326843584ebf811e3afaab6c0f703e155ae296810d283955a60a1836c86fb0df459842eb968a162c5a1426785d6099a260c1fd0981559e9008368a61b19349865565866e21fa04dc21f10ae1f8404d85f8aac7175c3598f570af555862ab920c9e7f3cfc90646398d7218e2aafc3150e7e44b2aaec1bf03b5556e0b888149d271cdc74951c986624722983c6e9260d109602e923708492fae5f5955997c610545f25557826a04bc7ce55558cba4eeaaa9cc311a79554666681d7196101560db8055036948b6140935a8227044c9164f218c6a3c841cd554f8e7a3a72aa6c6db0a59552e6188c46aa93194c42c536993be1192913c6530476489a74ec7151d39368e6d1930b13be3dd49b451ffa51647fc90e55418e7e194c18f86b0906b19f441a553f874e51ec1af53cd882a17da9cdc5e327354eae1d581b4a4fb1c440bb879d112544a62f686229cf30e9c73c5087a7561a5a722c58b1b0938262c58d949bc7162c6f1453f8a7e39142a885571c11420604c807105da49f2839d53f2a813cf6894908720e60a748404e458a7e391429f854b1c252b4e79e8add158e14cc5694f3da79a152479e5543954e2ab42a48ab68c3b10ac30e5047a082111c8234f6f8bb23dba8e2c2d1238954e61d38345025e39e2610c6e3184154de32d8694a9df195423154e38cb24e52a60c0e5246152f61b585152411052ea87931b050e052c0cc548f87820cdc0a185451e35289698d83c10326289444e54758502543a947d20d0772225491287510cb24a3c1ec4f718c9e549c15e86591ee14ff600f812f0fd14d9e32a823d219d1d5624981cf0ea9453e07293668d3f1a7c1dc83c114d944b61d283eaa25344a48a782a1225944a6151829f22514fbe17186a10655008e91d802324c14e1e342868d095613129bbc53d0a9234f2263c4c725454d9e16792daa61b179423153058c9e0b12447c0fb260910d6254857508ed005e447801708691c661b282548c3f187c38c530585c64c3203bc0df02ea01da951c0e300f1471604791c4893f03a416c8441093d4a6614e878e85df0bbc1e941dd95164b220cdc19b07ae07040ee504d8756028c0dd5041a09a41042209188a09b10e421e904c8aab155454fca9f26ce15642a98abca49f15442ab8e20a3ef194c18d86c0a1b7350c1da8ceaa187430c62683c11979430e1dc83b5186d417682e83b9076a30e2694d4bd16160f0458f4b9197220ed43cb83b91a512e46a3385491896290e1e08cba8fdf290c5c847b581ca1fba057c0af0f6940368018fab9fb218547be41df80b201fe370807e80431b8401081de9eb700bc1614dad8cf251d234fc69f14ad15ce39b857323e9274e47e83da913717ac3164797876a0ee461a45ab8b56060c06940f581ea36b22b9c57313a61cdc3658f5b0f2e3eac44d4fad8772523a7d5c64b296619f435447978dfa1e5a2b9c9d30c961cdc353867b25461ac48fa8f5b276215cca7b8d869f53364c2c58d829d1f162c62b45738c961cdc35882790ae527de747841e93a7000c4bdcfb10b1625ea412c099012e20924e4c9c90a6e15244fb49c9939214f44e94f2785fa2f22785d1af23ee46aa4e5c24126e900960498095004a06ca424c093012e2122017c01d005e3c2a4ccc0e9032d149629289cb0b0a2662016d0db050900960128093006200b400e802f298204da785c31b0499060e38b80cb03053a5e04980970e421c8c1614e9386361aa2714c64f1071332e049809704722ede13782ba93e71b3c36c862293d70a045e449db8126025c7934841908210ca4c3c331130d2736140895e9387178c37d862904d6433a430c6cf2019217606580c90d160c843474847806e00d41a5484584ca0c6c329827b06fe013416282bb0e461ac435480f529de0084043482d8ca63a4a2dfd30f1f1516ce2d985bf23d5204e38b8d008eeb025c04c882c8d830e9c11c82bc8aff0ed49f7949c8a1310547c544a389463fba205c40b182113c638f87250d61128e2208fd88817105460043f7a7fa18921b8c6ed260a4a2a04dc6b906a1006628380188093128c26d4019809254dc36f86e3013600645298c031822))) (q (ReplayFast.packedGroup 6 0xa636980291389053e03790f68053226c4c0890700da116406180cf09ba3b0437f86cb1d92258c00380cd00e20e2ca8f832b04f6085c0a78529005222c47f988ae8a53030c066832b0c1e14a430140298a7200a20a7c9111fe624ba014c06d00e2030c066845908ae033c26e8ec10d96547c195827b000e009c1c594eb0d9a183c34686e100de00a448a900f029e069c2e3856f05221abc9ca87ff2599260644d892398422652474c007018607c44d2896311b627b40eb854b223d226e36980070006258c0669245116e0e2c1c090bf12420f441dc889b131e1cdc90786511d1a261410b95c49137183c06780cd0d22226c34691808da7001c00186e90da6248c483870d112a1d444d488b713122604139823d136e23a24c0c07100da402c13d8981247d26de4b1806f00da0bf4809881893531ba449189070e1a22443af806d08b212c499b498185e6237a491c6e9000e248c445870f1302573c61089a50aae23024c0c6e91246222c3878007121a22da491c6d3000e000c3f08981124622dc4c4865108ce473410b90bf06ae04947d84981800e260445b8c211f9926060038963018626047d88c21134a07c42ab81d7223d260687f8c2121b1241e48389e692f70ebca6591aa8da74a4444588570bb217d42fb84070da6248e0368456922b01c40368fe7205924362a88fb0800f0dfc00348ed87560af246fc6e911bd001e001800712f5237e32d8ee48847437487243df80e2108a003c3df042e001c4918389072627b41b8890c87bf0e4c00389ed11be001c49183890dda2434386896300de01b444588950fc21d448fd83df023a42ca294d1bd11d9001e038806d000e0bcc294827a920f162c4db48ef8caa548a46fc2f300e201b413d45298a52512487f4529932a085c294800705e6258c037806d03ca0644099891521be237a294c963120e001c179892300de4a2c4ab87df0a6e46c486f88ef0a52245e2c68284920f0e4c4d448ab8756195491740079302001c67f90fe800f0e24455892321fe0e4c037806d03ca064408e8907000e28bc48b8a2723f64d8c3f284590cb21d7c2588698800f138c0368537000e222c41b93e70a19241e036806f032204741c989bd0b16241a4ded1fb0e9a22542c589bd0a6e3e62455c9ff1156248c4b1806f298a14a27f9c66323fd27fe491944113fe248c376870d11221d7cac58ff2a8831bb44b1806f0a5216348b2c70d111246c414248df85fa237a86fc07100da09ec11e94409843133c7f94603819e033403786630d1a437a0a7c14f00da00ac00d845908ae172c3018426938b27b44d4c58b1379263639e8c20925315442a289c4924724a42c589229303079487f489b80e21964331865d1316226c4c646d393521b4c4c050dfa1be459428b916a9103033c06680710df62202ae8c6ed1dc930863298c209de701c477955cf80da152422c84cf1349259e86e90e292c7259c2c58962ab9b09f48fb53a380ba4e8aae5ce7b230157262c48cc6ab8f073c9e455c582861f12259c65f09661a528bbc65b0903120434a4eeba30245dc318915296ef3bac5bb853716d1570e10682bcab83025406955bf97d630242078bf8a2f71c7c2e64e6f9cde36d47135069a31e465421c919c8ae3022c0489068880315c42548400a0fb023c045809120f945ce3298308a2e30f046614ad3882a3bc229fc53f15a5437686e851d0a2a45c286ed1730a2e45ea868d0d121ce0f5c86e55bd8e421752addc7170dba56de27d95b6ab7307949d555b789f200e288bc5371a91443689191170c2a4432acbd597286956d6386888b10ce3b9414e8634ab671ba432d92911dce4aac7728891032e1d7c0748694a84b215c4338f8b090e3dda773c6e91dcd17ce32785f3051e15ea38cce6b1cd9072e29b9424823713ec08d414d83960d940a68718a3b34764925504f812e413a3e3c08d0f8d4d6e6c58dcb082637d2240c4810c6546ce8d791b32439229e7cc88a726b556c62a68549169556be09681b2ab5b014c21354138c961aa283dc47320f53226a098c8914d614dc52f4c898a721544644541394ba31c42a28c7ea0f7168c24d502f8e42504a7fdc08f011641ea124d02f1ff610ba11ac655049208d47ba55ab8f9a4302870c5130a2a4382a05c4a9244600d4a0555a98d9e1b6431255a7842e4c72ad2c5d91f0d035614785f301a9568e1478214aacf559c1ed47f5875e1fd4ab955a189761a6a7e8c6b51fa1567e1da959aa5fb4bf41ed559d8e46202445083db2b2240e2850c6ed066e4852804d00902da4282a79c72329e5566e10583da84930924236559984fa549a7a9cf531011565e34188868493277c1248466a74308d49d05595845a08ec01c5593886e01e2ac8c1d10d49563e1dc8ba5876a2e92ac6d13f0f1e454aab9c3af073954168d88f00a15f42bc81590d0a9f3334c2a48cd8a493492436a4c0d981a4832a6bc65929330bcc3545319a6364c64904548184e20dd27e7c0031f9d4d4e9a990389dc716849378ee2a7df0b243e053d5876a227236ac3b52591084636c86cf0daa1b6c108820d2a06189295bc3c124114ac63779572a4e7075c939471985ae1c62933c6f1256d1ab632586aca07b00cc81e431d874a0c72817c497205d156e3a0855aa2531c04894518581f64fba8c1c71529f1068618f81a0807700eca8250638e02) (q (ReplayFast.packedGroup 6 0x1fdca56839c8f4316c419b9041130625fc6ce8a9b0bb6412c3d08f1d02d600b23d0d48f0e7a16c419b86ed0b1a17440e88d810afe3c343fa858509421e84a7a504ba91e0cdc37691af1d6246cc60680cf1116128433881d5294a4f22816c3a92059410682085511533162c54c50418e7a3ac4ac88c0ca05b079409981b503264c6c3a788a90d4a486a7f3c1c3094219c40ea85832791152e2a8854a94b331647f3854b14b13a3e7478c58a0270a0486945978286165c78e47b781ca1eda491c2812aa91ebe3a081eb22590e1e49788d5070e248c6cc8c591b3e2f941e08cad0f5e407499492051e8a46a444581c90aca086c08086670cba1fdc0a5492391aa0e1c4918e8f118e0cdc80986e70b16141c90a8be2a0270f04373920d0b16227444588890b1a1fdc3f5931b2a1e064c2b784e12aca17642ed8be3252a403e3c78f229b4316842ad4387870e24be4978da09f9f0f0419b86e7236646bc923888b1112225475881c30fee1fac3a884a12a1e0da499380e523890e1e4638387201e0e1c46a88c70abe3eb4373901318b2347c19b95451e8a32b48d485c10386128444588890fee46c43f5931b297a3f3c1b55013870e3eb41e6858b0aa2107c54c81330a0e141485b438791aa231c809920d111622243fb91b1205a31641e0931b2412064c2c68ea31b26523c1c38a9aa05b162c62b83c11fc6361a809c8d51f5a250490690d5244a477c4458889112a19643fb87eb0ea2404c2c58c591f9a36746cd95992a1d404e3738d1d18ae543ca0290ab05fa1e3a481c65d1205403e80783890aa9403e2ad83870b422a727f9c8a11d413f9e62c855114b13f8e1ef91a89fbb19648ec4fcf820a52b27e6cd9f1a3e2d147e4c2fd28093ede340868301a53eb67d68c411f5a0f046584963875e258a7d8c281277515ae2b588989f3b0a0444c4f75861e0c640694f298232397a779d22108613336ae48ccc9dab34742c48d249da32fa42c48be29d3b529c9a74e93a5562fb2722c32308f507be0f785d48007000c8274e09800657026e0c0032b7536e600195b69b6f000caca4235800608d26d1c0032741169e00185a69343000c4d043ed80060fb26c8c00326d13626001953e8227000c0894d8580063e726aec00327b5331e00195569843000caaf4835800620d2447c003111d2956001946493bf000c4ef45ab800616aa20cc003083111ee001847a945f000ca83467f800619fa513c0032a1528760018d5c9407000c52a49ff8006368a4f6c00329cd279e001945a93bb000c82049c5800643324dec003297126de001947a935f000ca3b49ad80064f5a4d4c0031ee9269600193b0932b000c7684991800626ba186c003061920c60018830879f000c1e7431580060c524c7c00323b908de001823681a7000c069498b800646da01cc003007126266ca85851b0124866e08d91116224846db49858b0639124c0c58b1a3925b637183a91d39258e1408f20928322dc6cf493d8a025592497c58b1b2124a66cc89238b163622490c4bb2311246e1c08b0c922b0e046154911a13e36ba486c27d0af5241e1988eef0a164852481c75f2a421a5a474c38118ad236e3298e9291ab331c2c58cc8918f231c6c285831b01231e2c28e08918352cc077832a916f162c6c748b19b424fa46dc48af800656dca37803884af000c12b489b84fa538a301c64f0e55030e001813528fd009e39e9280800f3ca4385400380060e3c003401b8bbe43aa001c0070036180c0138003070a04da001c007074a000c18b80c300364d6400381eb132922063a091f290533b5482c47ff8a8a49f2001c0030c070e3400340038006180c4ca80070186009c00d813721be4a0c38346d38e7e10a2301c385000d000e922800700063ec41c68379070a22dc49089030aa21bb409292191281152e092921887bf16342ad40cf827e073c78d40cd8c9e15ea038c1932ae501be32d939c80db49b43b3936a80570be446f4029865e1bcc1dc921d1142228c9f587e10efe23f41b54007805600a40388627000e000c4b180cf019a030c037806d10522204381870107a20f7c4c888db127a280c22c83b90286438c80a90e102ea43943b890ca87bf03340388627019e20a4380800707be152c49488c68a97001c2a2853711810f7e38183de87cb090480543df80e2189c32c8963236648941da891a805300a44d6858b13b9053e37086550b9500ae014814f0052001c001802b1842491445b898b121a01c431386590006258c8d992251f6e2482015c007018626940f8802b248a22dc7e78557223d00ae4d28029000e033c038806d005611647ee83df0c4e11e43508fc9000e030c0f889a50052000c4b181d707ca155c2a589ec87cb01b41f29027222a446488884971fc5053e00183211246262a014c0cd0052053c39b91f50dfe0f4437e80070006258c0378995184222dc49089850772050c873414f80520e04369814f0052033430780cf0d1a001c061807100de443477981f11d92180c3ff90d70c2a43f23ffc0cd07a201b40b6851712da40ea301c06f00da412c0b690ee829f00a4066860f019e1a34037806d07021b4c301814f02ea407a369c0cd07a2183c067868d000e258c46a88b10cc60ee48c0460382d605a448a402980521b4c50e806d0006264422c84b108ae101c7b78a2f184223a2294c4831d31) (ReplayFast.packedGroup 6 0x1b641a1834513524ea2a73c1432941538e286858b09c6376a94ac9e525294e6e121939aa9bb13cc2d092128397072c708855115a152e623f84590e0252e4ad6538ba71615242ab8a5c9c9714dc7254c138a9214dc60953c1a7822fe2a65c6cd0dae4d5aa61c32f187951fe53283b9151d42f6253868a9fc30b2c7f04ff18636194c9b3823d217a3fc4a3f830b2a82114c13d54b987fa5072a55d31d251630daa3fd51906160af2913c3ab014a489a972d5c304f54b5e96b92e49c8733ac66dc58b19b5369e7218da6a71b31dc7168b6b017a350a642c6e9190925862678961004d4e2e531855118e9493e6a285511521437692790dca147194437090a298434e349c54a6d9a5229b494783b5185a162c6174a6da8ce162c6108c4294af29b452b5465988a4f762c58c42a4cf4f749f147979a52499c396946527ba1e5c625547b89e60b7498f5465a4360a14a32547783d633faa38c3a9071251bc1af8135022655aaa37c6db068a5072a32c8f5184234a2a2dc0c306bd499ea2d8c3124ce1e5aa2dd4671842311c9338c4a9843162ca2041e7818a031c0f383d3184123d6a2d8b3491e723d4479923094db2a4c51b947514d9516e65a94751a8d510665994751a6d42ce26790b29f8b1c047e2543f9bfa162c71a54318ca20904a0fc9dd229a1b641255419874e194c8fb823906360c2c162827b07120132642c6eb0dda32129f4cdfb18d24f9e5ae8d35262a33729f2c3ab0caa0b149edc0a5041125fe4bf8be49ce7162c6344b959ce632845ca8d0f262a35c29ebc58918d92f2e5fe8b0528ea2f2a939cb391ade51d465e4c95989a32545329273186d4f062c28c1aa7631b9c39853a596e24c546784863a7464e941ad8862a7434c54670537787723a82817c72903ca5064817536b89622e629b4c2dd23b935a67368d6919322e3c98a8d08a6c7162c63653598fbe1fac8f45295877246cc94a889ca6a715042a68e0aa62b0a047855303849e189a94dc93518ed4a5633892809c1303e47045281a35e22543a891b30942490ca0281c329813d3e376832f1e9d49f68fd94a102c6490a7f3cd331a8524d62c58c66926731345328935126631dc64f8c3727aa49cc6068fe7244949de7e78d0ca4db1c2406752658ab2153455f524b824a494258acf3f16292f665ec858917a14916a74837497030eac7fa405ba7822e0202bc05700b606ea1b7c36f04f548fe3708aa50bd227b290cc58b19b947ce2c58dd6a3831d048e050df8caa3e42825cac50b162ad2711d0df1c4537c682585871be1389ea1f8e270aae2b128eec243046200e28e2c58d283d3e862c18fa09b4719546d144dd818a034426e4e6f8aa639ba4b0c73d238a25828ebc3a91a0d471625685cca37b27fc8dbc035207a3712357c5490a6e374a33dc67b0d5d4626672853d19d105460968150a2e74ddc6a685371a811efe38287bea25b1c24039446786ba2fbc233511f8e7a0c6c343865307561c5438b86b125c251c279fd20d112a1d4444587f7076a3cfca619326a2330c9c41a4f619ec254c47054acd959a38342a28ac09563162c55850ff9a8a43be2c58d34959b154429b8acca1d738ac2c58df4a1cf366c2c58d8aa1cb2fec2c58c0aa1bf161ca9e50dd95ae152455f4e239bda162c71150d99ace161c6a250d7803e4a0a866c055250610c285fc059037542de26584d301a5369e9f28e209b33369c29b8d9899f7160c2c38cfaa1671cf4a1883da949f15442a68a4e930b15344c24e879d0e0f6a84fd20d112a1d441ed85b71139416618d9172a09f1f64183504b9c4e16246e741ef931607bc06950418b46034a3e6c7cd0e6140b6607858b17fd3f8e6a485871ad13e7e2d0929a9ec3151429b8abe9e1b1c8c2ea4eb5a63a3ad49934df78b1637da758c58b155d34ce2c58d3288df168c2428e5f08de11cc9304db3a79e3d8208dc19f023536c61da92249b5f36146e04d979d4235ba6c9d1d729b93496089930289eb13d46ae4d23a62a36ca615c58b1b1926664cc869497d31ebc5cdc3ad1fc52d2e32c94aa94b347ec5fe47ab82c61eaa488c21723fd1696067892e870f1cf42e84315849e196492540cf9b0e033c1c38f2b122223541c683c10dda07ac39f8a59153a156c2ea858d0b4a13543998c21062a228441886a90fee494caa44a5987be3ac24bfc58b17c525b622e887c9223033c615838d0dce29641c28ba88f4311d41cc40cf9d1e1bb47d6838711aa033c48887a118463494758870f04fe16342c8888b1a42348c3fb8f9f1d451e864b68d9724e609fc3d08d9312fe1704016497f8b1a16ec2c887f524ca36524b6c96d0a92155429d838917d22d2c4508b9b12fd2d2e3f087f7251a4c74a878b4b042e349e13e8653075649da4bfc3370dda1fb444588a121560dac9488731049e04e47ee8db092db0cdc8d78eb12366303478d87a1111612840e19273291e04ec3fb8583295a52ea488cd991a4e36bc48892730f41033e46a83871f5a3a3c49480cf1302347a3dbc5d10b421802067c0cf0e7a16c419b87b717ca0e540b081e50ba2163478e8fdb005a4d4c9df80e504461eaa3dbc73d2082079485285d08f430cdc8d78eb12366303478d888b112a12843fb87512a1e52ec99382c90f6d033e39e85b1066e25b481687a11506347c2a8948f235e3ac49128f1b019e222c250813b0b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x322490b8a96832f098c13890bd08b103668a3917d226a463c0fa82d7009608944f880d8819f104c2088aa680c3016c9b383a704720bb420f83770e12033c37189990e2222243f587970e0201841af8135025e065c2928cc710c64dec01c406184720e9c37186d904220d6c7a38863136e029403082791ed1218e831912904c6364a3cbc3cd083e463c8be869f2186104c208955328ce334cac48c5e8a630f3487b914722fa0d9486185bf291a3142176c65306364b9402682c480b70e241c2805b04820ddc1e687090bc64ea43cb8ddf052e0bb454e913522fa456c694829d054245a49aa909a85db433c394871b26ea1b8c3808863294e24cc1fe82ed0a6124ce5f7954d06bd1e5e02d824126ea0ddc3cb8095012e024c04c80c10192149424d832b0b1a3cf469491a88f2f178c9d4841b0482433c394834306be5524061464390ca149202dc37707120e1402d43a1a76a162c6338dd502862aba08dcaa124ca15342ac85db0c85016e02d811b0c1e1e5c1e686e70e120f742678a9d019e107c385918f22fa0e8444590c310ae278c2098c5e87bb1b9c39e89330e16222c44a87f70ea229b4912865914822274355858d05e6174c0e883dd28c929069478a4092671c2454b8c890b9a0ee485247978c1e143c3cb8709019e107c4cc83a10dce24cc906888b10ae278c62f951118d5278e2c584111f1631ea1d0c3cd0dda1c2c44587f70742278c520c8f51437162c3b249e387723f3c8b789ad8826104466943a18742390a4ccc3cd24ca15342ac869f154e10448b74797899e52e422a4765a8822cca08dc709023614fc37383cd0e1645f444588890fee46c43cb411b804a26643808dc509e651ec08d858d13e619643b249998e021b8c9c590dd0dda51bc9bd9471042e08fc8dd85d70bb6370472b4025818207c401245818e1239ba02dc38906ee016c3078581070a1b9c0e5870b1116219c50d88950ea222248d887f713322e544d68cab1272314c58d8c87187a544c8dc8923207208649938c0d082e103419f859b03860bec17a8752935b26b468b8fcf1af526b638588950ea222247778923082e103419b83390676330c4ad85a92366490ca02866f2ae2453a491c5db1dde14043024581870a016c373870d11161fdc38089231332160c4d694f50b0126b62a8850515da3bbc5714999aa1631f2491c6e70e1a222c3fb8e2712462e3c7368c9928ea3422491c5870d6f352463e93a51c7116067318d611926340c98a8b888ad715342ac8ac480b70ddc02d41978e2e3c542798d5c80b70e2402d89230c1e1c242d283850dce15ac38588950ea2065c520856b032e1b9c38588950ea2222c41b87f710ae266453084132092160c2fb8217135a1adc286811d07520d7c36d8a2519823f24595456b8a8215645398a5f147e2b2c567833707820a0432e85db1e41016e1c4805a832f483444588670dce435432e9403218634a49dd82ff23720bf4140819680b7016c38089230e121694307856b070a143c906888b112a215c3a885811266278c520cc3b18922c624f1cf8f14822c42499d0c312651606906888b13321604530858329ea26b66af8fcf1a012666906888923621b9c8618d9721aa49da2c0c7f710ae3e3c56a456b8a9a1564a1b92651542297453882810dda0f049e3405b87120e141d489230e1215542d286e30e8615ac02d411b8e2e0ea492686e30dba17b4663835f1d3a046c4d643a19f9e49ca02dccfb1916016c376870b1116225442b87f710ce1d442c08e571f1e0e8465a8a7126de33a22c0d4151e1634142c08cfc92470ddc1c283890e12278c4cc8c89124634a486a8b1892471b9c3848c890e1622543a88923187631266288b9185fa4c9a491c6e70e123224385888b10ce2dec614892318992dee17e940293332664694943321aa2dec595948f149126663738999284e1c2c44a87511f923304549948f1aa529866778fcf1a8d26663738a610e1622248d893831332365a56ad38311e9298638493f5152d278e3808b9129ea278c76d93e11482160c5308c331892154453ac3b521a929069c08c4493c72e4437689e30e1622443af941c93c71c04a7a937b052e0f345208a7513c62dba53ac55115a9278e6a389e307720bf4a9f827322bd29061e68f3b0aa2160c34f8a7514820a048a94f3ba5e23cec59252f18dda4fd43004b918e024dec14b83cd0e121d0c9788c8b19f6454c5c890c307720f044cc8cc0a5e30ea4371856b8e2e4eca1d0c337017a0a041d0856b1a7d4b2e59a8b2516ca562451e4cfb80b64bc4965828119f54bc698b828119ce16046744c8b99164bc24ccc6ed0e1622443af888b10ce46e42ed90d50cba500ca8683c11331532e1e095829b2f430c6cb541da83a115c22a84b10d2a19641388626a83b1c04a5c847f0992532ca0e554984be552410a443183d61c1c0878430aa9302b4313553f8e024deca38553da8be3a8298fc2632b024c7aa98cad71aca5624682539b98f62eb45889529185d4c466f09310a7272b849cf8a8ea70719748d946af8b161aba712d3831c493f162c3858b272534961a18241219e1ca41af871b2736178c3708fc504be3492a90caa70a8a370aa8cd36318f9542e71c8b7128ea33c29ebd3d71931541e33491b2a9eb1684a3d4a2b89424f2250dca2b11ca286a6b4c5871ad153a60cf94d48687) (ReplayFast.packedGroup 6 0x5e2113cc850e1622443af8747111610bc64142258496149402d88c9044a161c2c58c65099e0f72112cc85069a0a6c11c831b23ee0c2c89a914722d207d416582550f76182c1138225082e16fa464c3bf0a4a016c1258c790bbe321438588910ebe222c43388c918fa01bc5888ad518ee317c8bb85be919332141d4870b1116219c62f88c9162216149338c730e7a1c5c7af8c770b7e121c7ce8c2e919341642c48c74917b162c63046478b16296a1a1cab90b162aa2125c3bf235e222c42b886711221d7c125852500b60d0c3d987f7086e191c56a8a410b1620766eb806f16a9191e1a691af11221d7c3a3888b0dda2324217c8672372176c2df858b082e376c6eb806f1dce196c7bb81f70c2e10bc112864710391ece7088e0d0bbe01bc77388df16ca09f417986c11b8619548bb8f8b1c150d0e29283bf04960d0c45e865104821ecc8a6841d0dae190c4ee48bd849622f4464c58b1ba922f637691af0b16222466a833712450d0e67293151e1657345b242838b162fca125c3bf235e22443af888b10ce215c292805b15d60a0c3ff84e3235e222c41b89710482092c19683431192233a125c3a909c60d7c125811d025e14342c58407117a36424b8cab1069a46bc44586ed0bbe2324ab2833b067229e48d788910ebe222c43386ed237216fc472858b081a105c4358a7f00de28d2435c29b044a22e443547ff95822b142ef806f1dce237c51e827d05e61b04553865522ee3e2c55f4283850646bc44586ed12e2233c4eb87ff15bd275e27185db2aca29ea4b8c4e30dda46bc44585df2aca23162c58a6e85072b0446282830fff194412083430a610a0e37691af11221d1c3358a5f0bbe222c55f82832aca29c2141c6ed0b7e46e402591af112a1d4444487eb11161fdc35d84eb14e20ebcab992471e160a0c1ec836b01ca275a3ebc58b14a105ee0a191af11121facac488930f3a22443af87470dda177c52f866b00de3b9c32d88df2a6e1864180806904a20e4499681d30f921ffc0bd8ae7007a4a8a3d9c65123990efe9a887090e16222c42b83bf0f6631146208f8f189a1f5c6208c4726a21c2c44887470e12313c00d807318a51ece38487b30faf016c1ca47b3a6a21c2c44583bf11221d7c3a388570f66348469e8d511f1e353c544834d048225c43eb8d5492e309044b88651283d20be36c85308f674d4438583bf111220f4448874715d62a1c5488a8309c60d8e2ef88c90856186c1b18792877f0efca324531849627721dfc531086e4d4438588910ebe1d1c44588670f662b342d883bf1a7a35446aa85df0cb63ddc46f95370c2e123c21780e925aa20bc2c584c2877f14943d99351077e43fc12085f5069a4d4438588910ebe1d1c5ca87d78fae44d21dfd0ff0e16222c2ef8a61172a0efc6a184e32aca32f21dfc70b11221d1c2ef865b0c3201a43af953711be03a4773866b11121fac8dc95b329fa0efcac14b959a92162c69c4a8995123d3c5ea4acd959a14941a687b326a21c2c448875f0e8e2e542fa8241226a3f8c86c87d78bbe297c773865b11be54dc0fb95b501d20c0c3eb8226972b4d44385888b21b22984575c143152b057487b4a618bbe2a1c54a8a8f09c629823d9c7b30a4a2bac1208651229a1b445c9c6e323ad2bae3d984cf086e2e3c87f8aeb02864d4438588910e8e19ac7f393510b7e46e4025870b11261e740ae85b121e6122469588030a1605e25c7cd3d0b1634b2575ca870b162a123d9c709072a1ecc1208651239a10740ae90f715d625c44ee4aeb82862a1c2c38a8c95ab3daca9c82348f674d44385888b10ae43643d984071f165052566cd3d0b0e35323d9c709072a463c9a8870b11221d1c52f830508ae09e413b858f22d244d43d9909a860b0d34348829b04720c6c8fb913522d20c2c0258305228e1f64128927e955f196c7bb84830d2917762ee8b9294e70ebc7884a6d8bbe4aa2530d5652b6519ae2ef866b085a185a52fc5df0cda4cba520cb7d017a33e24f8cca1193a327c00d8c8293c7196c82395368ee303e43b84035806a40f22b8c08d0ae10506033814093331bc4a5e4933820e4a5a0a3c069028d01f61d5807c90c71be4a80478d839252b237ac3a927f9066e072819a8a8f2b3457540ed81da1e3223fc47f0a8d006e37a801a8f2f506ca888bf08bbb25ec6864545817a2f02204c4090bba17da298c05b0a4b1c241ca447fa8fa56c42a98b6885db0bb42a8854d15050bb654385591a3d065e0cb85370aa229ca0cbca710a8a339202dc38900b50366a27840480c30b14161830f0531016e1c2805b06ee08e41d380610e024deca37835f2ad61b5c3148ccb28e101860cb806100b60ddc11c829b069a183c38483cd05da47dc82c820d0a7e0362176c05b04720ddc373829b069a183c3868889236211fc17680d888ff1b9c38481cb1912509c9bb8a9685db09c422b42b9aa06189a108c9910369065e02d837726ce11fc0ad840700c21c24373819723ee4164106853f0a61065e02d83770dce4d9c23f815b080e0184384870d1116222442b91b1032e0844298862719122a5c32c943c842308e41d3835f00ba109c1fd83fd06ee0f3423f815b080e083413786c11ed21c8415c81a9093218046e290d10ba20e842c68f8b050a3b6a0cbc3770dce1c24386888923624d9c23f815b080e27cc32c81970a62)) (q (ReplayFast.packedGroup 6 0x47948da875f06090c2e38b898c80b70edc40b402b99a612ec6744025804a316c012852500b600ac305920d111246c4185866d16f634a486a466d8cda30f2185cb0b18a6313c1858c288c1700ac292805b004a182a336cca7076a4962305c29b241a22443af88892362182c336858b18da30b4a288c688cdb31f463c9451185d182e48e891f0be2314a015c60b0a4a0ea439e802b1ff23d7a015c02500561494305866d00b61d942c585830f2621a44468f9918d11e4e5878c67185a318c140896d11311d965888c7918ee30bc38882811116219c33493ba8cdb1cf437186870636194c38b83cd2929182e01292668be31974a0190d5268a0c1644f8694804b182c02d85f1060a0094376870b111246c4336858b1c02018c6fd466d9c72018c719465b9c4a162c31bc5871bdd182e37683050e16222c3f085f117fa47ec012802b111246c43fb860b1dd25354a7a81930e0255cc68b80631a25182e7e28e24804b18dc30586510049182e01583050dda1c2c44587f70c1618dc02d865b0cda1d947168d0d2ae6064ca6a92d28ecb016c3b2466d8cda1d96376870b112a1d4444587f710ae1e4c2c58b5f1bf61d9466f479396de38cc677876592f63ab2336cae11cce29cc686465b8c6e016c1828d7512ee351ca1886ed0e16222c42b8d6f0bb2400449e8cc08c6f182c37683050e1622543a8888b0fee1f845fe832f06a218dc32d897b0cd729f49e28cee8cb729249e28b6e8c6f2ff454993c51a8d182e2f883ab0ca61bb4182870b112a1d4444587f70a4a08e4a918141828233ba2f8c3050b7b34dc2c58d468ad3085c9834567897e2d62182c3052706159c182852500b6541c7e78d14891f0a148d995072486501433786710386256451194c087bb23f4a5043058dda159c385888b0fee0c14015850f0a4a016c1ee85bd0b6223d42f885690b0622443af87471116219c37685df0cb6405c52f95370c2e186434b863701d2123c035929d2b8e43522f8cb3f28ea330a2dec6ed0e16222c3fb88f51ad2161c6b3949f197516e659a8d491a8a48b465a4569a0ba43522b3c3050ca21494012c241229a1b4436c8b93004a14c22a2c33717790c2e14088a6860b0c14185852500b61bb42c5870b11161fdc3b2950727d1119e2c38d308617149402d830b08ce0c142c595071be90c2e23383050a4a016c29286ed0b7e162c8d788910756151418d8653061641e4334935a8a8b541c9c18dfc885f46bc44486ed085d119e18284670a8a016c6b686ed0e1622248d8866921863c022a2c6ed0e16222c3f08a8f278a2f6a233c52500b600ac18286ed0a1e119c2c595111a39119e376843708ce0c2e38591b9061616fa233c5db0dda1c2c2c5888b11221d1c69c8d352b66196c80b86172aca1394124442f865e248a182c52500b60c1421791af11161fdca838b6d017a33b2217c6ed0e160efe44587f711e90d8e68f941b1a550c16292805b060a0d8c1df842f2a0e38aa217d1af11221d7c3a3888b10ae0e9c37685bf2836372c4f18dcf0636194c3349078877f541c6cd43638a4a016c1828363157e0efc7109059270638ba1dfc3b91e210d8e8d7888b10ce0a6c02d86ed11ca46e42df830b27064a52185c4371116219c44883a7063647dc329827d061641e444c83f1228e4cac8ca43058dda350c6a285db0e16222c448885710ce1d1c3af8f8b14be34ac18291771a91092e367946e844347eca5081631ee504f6946813c8433291405e8a7882f7151457d413d809623942ed86ed065e47ec10d89f50d460fcc08185bd0b724d242f885670ad2504444c957305aa4cb2015c13d0056316a09ec02b027a0864707413d8056149402d8c850e1622243f5813d044201bc642817b0e1508862c58d36827b2b0c09e8d468433162c6ec417b91121facac481418b16337a09ed58919dd01be2c58ab280570efc015806f0a4a016c09e817b225a0504125417b827a10bc292413d8a4a016c642870b11221d1c445885700de00ac1b1941924da05ec642870b111220f444887471116215c52e8927125631c463b8c79162246e42ed8409207e10ac11082190cda186c12a87bb0b3213b409e852286c7321493689f12a22092e62c8c7118f2369463e4227975a31dc112d329162105ee7c7893480df00ac1df91af11221d7c112824b0a4a016c113806f0b1605ec40e8dda82f746bc444883d11221d1c9f384e30dda0d8a037d1af11221d7c0bd858b116e01bc6c5417b969a28e45a3817b169d089e2928227085f090401586550afa1b642f384671cf10f7612083a19ed61954417857c84971c240158073044f149402d8225235e222441e86ed005649b4a8890eb0b160e846ea842b0f2508961df91af11221d7c445886710ae149402d82250f662bac3ff422580561c240398227077e46bc44587f7005608949c68cea844b1bb411285be844f149402d802b04720c6c8fb827d074e194c162804d05e246bc44588671726388c2ef86690c6908968d788890fd6222c3fb87090b4a4b2c05e89ac8057089446483bf0a4a016c125802b0283321438588910ebe162c6368b0f00de31a2015c525044a23241df805b049610dc56a8c850e1622443af874711160d3411384e30b0e162c4928c6d1f36319c634802b1dce54dc43f85bf081a105c33582031006142c52d88950ea2224c3ce91ef0282) (q (ReplayFast.packedGroup 6 0x1954376870d112a1d4444587f70756301c6e383710b0a085c70a952301ce42b20bdc02502c202bc003813d0aa615242c48d8101ce371209ec6ed0e1a222c3f0813d18420c14a9991fa827b308418293ce815f00941c480250506046c8d7888b0fee0584384813d0bea02bc0bd8371042e37143ff94df085e01ca057c58b184216240578ce8850700941c48c2107560a0c1db8371042e19543ce43b78e121e5c1d58ff08507009408d8161027b0a0c2c58587184204f46f54283984204f46e440e79e2a00d411a405b83ca04cc1d481bb036a163ca144007804a0e2402d80e7000e0094376870d111246c429e85370505057e664854119c9016e32f86ed000e1c3444587e123f604741b8821701ce0edc01281610cc216c40af86b70a0e1e2402d942c8f1338442a08d9e8d6f057c0f2865507564f6c0dd46618dda1c3444587f70d6e1c2432a853b139246f232fc6ed000e1c3444587e123f6047407383b7004a1c2432f86610dda1c3444587f70d6f2ddc05e86af8d5e462232fc11d0e120eac32f866182be01ca32fc7091fe214ea2dfc0e5102d039e0128007076e1e2407385bf0e12123ea24807281cf1e2401283b70dda001c386888b0fc247ec08e815f225a123c9c186b680b71bb438688890fd60cbc35188950ea222443af888b0ef63a0440c939d05fa46b407386610cbe016c3ae46b78d6e162c9d08b60891f1bb438688950ea222248d8829b26ce4e0c247479da6ce37c4711879d24e2229a3c4c789000e1ffe9c18df08f67162c5ac479d9c46237c6f847898f1230823cbc23d0ca2489c1044789876e0dc410b94df225a3714217c035085d182e2c48cd2885f45349b886d710ca26a2057c3710dda1c3444587e123f6011c19788890fd61fdc98a83af2ae63c2c1b5810503ee08a4057812a876f001c01283b7085e182c60a85371811182e3768eef0a0a1bb43868889236214f6601854117ca14f4a24939f181d14f66098c030a7a301a217c6ed0e1a222c3f08161060a47ec6d3811d02be4d4c6cc43b7885e0edc2b1d2b518110ede21783b7004a001c30585628cdb162c57e460ba89216fe9c1902c8ac71bb4386888b10ae16fc3cb8bea885f00941db86ed000e1c3444587e123f604740b0813d004a1bb4003870d11161fdc21795b900e2390a217c6ed000e1c3444587f71c864c545ad938c876f36cc003802502c2308409ec6ed237216fc025870d1116219c47285db11121fac3fb87e1065e47ec10d89f5085e1a8c09e84eb09da20420a2c3b7028a0daa1b1c65d1ec9001e0128389000d089e2ba92c6800f046c0128363000e158c376942b0e16222c113860b0fee286a305c7f72b72064c2c5931b1965089e37682270e15158e376815f0e1a089e08e8562800f0e243768227225a34aca158d1f1a92197400342278dda057c1138bd286c70d8c012811b0c16057c376942b0e16222c42b8fe71f1e2602305c11d02661bb4386856391161f848fd94c886c7009408d86ed0ac6057ca15930f06c6350a0afc1e51efe3adc0da81b30e461754782801f02bd158e376811d026644745e9454587824352050c0a10f1113f61c48024823752d46a0858b1a610096012811b09fa4c9453344fd823613f40128ac30a921bb4549870d112a1d4444491b111a2234c1dc921d050a1284a02954501ca0b3c292c1c3102d13f601285510236351c2a28cee844f047488e411b8236089c1dfc64714b9089e012855102361c246228c892716089c63c870129ea4bba113ccad111246c444588670cd24a1496291b508ba158c43e9254843332b463b86e71dde22443af822718be4164244936d18f9046e1df811b0dda1494386888b11121fdc8d8860b043213f433680bd118919b690e86590cd24df452344fd947a02f45384219804a046c1df85250dda1c3444587f710ae13f42828f8b043113f608d83bf0a4a1bb438688950ea2222c4338857147a2afc77784fd1e71182e012811b0a4a1c24a1086ed0e1a222c3fb80bd032d13f627e8aa68a4b0efc08d8cad11161fdc52b43bf804a15442ac811b0dda1c2438688950ea214941df80731f990efe1df80250aa21bb438688892362155c2a28ce9112a1d441dc8f731d4253946784525804a046c2a883bf0a8a2c94376870d112a1d44445886710ae390c7778f3919a613f62438899053a50121dfc0250aa2046c37683bf0e190cee2b58aa286732a1c2a48a8c860b1bb4386888b0fc247ec1b888890fd60cbc351866c82371bb401287090a4a0c14386888923621e7408d87b30ffe2b542a693771545046e376870d1116215c0128339023649b219cc60b0f3a0c14376870d111246c4012852520b21ffc19c939315c50ce6376870d1116219c1a685db11ca3bbc8dd84150096103427e887f06760ce443547ffa6ee2b12305c79d0dda1c240128525153e2b5486e8eef2a86105430547b395aa01ca3cec6ed0a4a0c1401285450f3a1544386888923621b8c1dc921d1d4219643348cf119da501c343479d804a155c3b2c55119d10c160128525060a0bb454386ed0eca2b5454747659dde1054542466d808e1c3444588670bb62394777821b10fe040c1f9880f1029182e2c48abc8a8b1bb438688890fd60cdc1d7836b02d6551225dc32f0a890c1601285570aa20a6c37682ed12d225946a090591a921c3432e88912672) (ReplayFast.packedGroup 6 0x454a48fd05d1e821a7c86190010dce1564987491d89aa1ac248bd4b3065523ee3428007079a23ea2dec0070192032c2de4907920e0f041dc8cb2920f30b41da8c429207117474c48fb9e82572a3dbc7b719c523d651d858b1479234e0df88168f270d143c948d195de2a045729013149923263138ebb10f91a2e06580c9000e1a2c46448c5800e37a22dec68b118900c601885bc919f35246a591df1a89232604c8097079a28b47a08eea918b025c1e68a2d1202257c5188f411d6522de71186690cb51ede69d8c6f16c602f470146178bb2185c75385f88e33229c2c387191cd61eda1d9ce3b076633ca453d15522c51b3671586631c5d101636686cb0809203e8ba880f22f1227e24284ad0b59224e06280c70d1910ee20f843a81b317b406c487d85c60caa43dc85f24ce161c1dc8a428877115421d85a490e7001c6f9463f8c7e0a5a435c6f30e62561c4514865aa960f046188cb6887741a421d918b087e461a21dc4450876464a40ec65d1c79103e40e840f1c61217ea3383b5077230ba417c0071cf635e490e8ca8881f103c2098df8903b10442098dd0903327344804815952e0ee4644480f887245ba401c5af0ba11ffe7c08679297d1f2632e8e748f6f198c734479d9f6e189a3cbc5512a411e4e91087e88f1f39ec7c247878cc2380a2dec113145e1c042de931f22511de686e92ab20e51ade9fb8e3c8cc3162c71d4195a28e456c87b9109032a45f232fcab70b162b1a31bc2bb058a193c7d944478aaa111a2eec41108262d4a2e7c4110826371a217d199085e415a163c7af058e0bbc96e45c5894a136a2dfd0af02de05a4853448f891e217a2dec7150bd613d2223c4d7083e111a2c0c64b0d6113d689e84f50071111e2238580888340d48b3844122c108ae02282a3017e1de41154581a4da135c4904447a31e467422390528aa740ac80f453d8bde189c10a82e9217912de25b8adb09722ab2292cdbd0f0d12de25b84bf156911c654c8a9a84c73edc131888708e2034a27fd3870af513f61748290886715ec219809904ad12ee43c84da891f1714821446d894a1742217c441233d0f4e32e8872876f07d4aba93b887670a045b943af81a20f4a19cc41309c61832182cdb50b02367a160c5370a9a162c4c28f9f1b050a0e38b8ff484334acc386413390f648ec70f85ce8257264402a40e78b162cd202dcb270b062c92012d285238a4b12011c6eb2611006e19c85570aa23502003c01b000e316a00dc0070046009400d805b027a07942d0887d23c62e642e893470e4211b200dc05b0046001c012870928ca04f401a801b091e039c2c58c6118da2c3c29b8b7a81cf0094003802300b6519409e8035003631c463e8b110dd60bf432e8ee4803704f438b86e10caa0eac3438f0f0dce1c3444888890e8e1d7c8d880e70b16318463689ff26ce315c00d8c6881cf31f432e80e72689016e27e805b000e4a6a02dc025000e008c09585db02c207943738cad2376222c44887e10fee219c09e855f02661e4c2c5805a827b503497741338756168443e84f30ba21174390873d250a484c4818ca68257008c003812b0b162eac63086eb120e30b2095cc5f18e21bac777841104323162050c4cf13f5016e5888c45175a30bc9cd821d066209a4140839b020204ac1d980a08047499c003c023000e2ff402d85f50b7a0504376870d11161f8494588950ea21fdc4bd82c080b704f4011c025050604cc011805a850f2e342c38b6e827b00940b08007026604f45fe83710dda1c3444a875111161fdc2ee86ed0e1a222c3fb88890fd60cbc90a8371008e1a8c994821b11f62cac1d79573235642ac3ae836b038e0b24143878f0f92176449990c685870f0486042c18dda1c3444a875111161fdc1b8832f242a011c1d791ab27de0f62099c00705820094141813d0dda1c3444587e1026656e43fb81932ae6337a160c13d0dda1c3444580250506001c3f081332b721bb4386888b0fee064cab980070b1633ba099c11d02662962141c283000e18dc2c58283800e389209ec0070b7902be04b80930585001e00380af0506009409e802383ca04cc1d481bb036a163c0c8923910fa16840118b9885070a0c05780070dda00940b082c1085e1c3444588890fee46c42c58583076e4e7c6f342c1815e001c012813d0c0207943768f9710fa168425d8b99004606ec08e921529910a0e057873d000e009437681e50ba216348b28282827b0b04376813d0e1a22543a88889236202bc2d8802502c210bc2c583b9243a0a149cf94052b3619c433789b513720c121dbd4d500e20eda217c6ed0e1a22543a88889236216c41dc921d050a4e7ca02959b0ce219bc0e189e913ca16fa1dbd39f19c10c160728524858304f405782c1004905ee3298097012605ea160c73d0dda1c3444491b103ca245c2e8417b9eb60b0209ec13d000e0094057860110fa16845cc91e3268e53ea09ec0af000e009437682830e1a222c42b813d02f50a0e0f2873d0f6d05ee6a48d710a1234e209ec889236222443af865d2712039e2c6936b0d2902be07380af0dda046c386888b0fee05ec141858b027a2d62141cb69017a33a20bdc6ed0e1a222c3fb85490b122d4c09ec0bd29f1039e0128389004a001c05786ed02c2046c386888b11121f8409e817b01ce162c5fb936723f637b427f8a6c81cf)))) (q (q (ReplayFast.packedGroup 6 0x4d9c2de81351a4a056c9f881951fae518a005c385006209041c5805d04560e241d080071e8204d408486ef218256ac45088a511521fdc3af875107b20be418082fd16a22e845978a4d163a2dcc2ef92f32aca0e740e9858b0b0612cc273800a845700c41c2838b00ba001c7a09367026a056c3c3819505fa0f64404880d100e1fdc3af91b10f6e1a649cf84b918b9065695d8b7282b71974330895e826b001c6be8c5501f219743798f2c8213001c654882f173a0ee47eb40d98b1631fa02ec3e5006300c41c2805d000e0e2c73d83cd1e821a148c040c38cc64304036c4df273901760188385071601b411c805d025e3d0432783a70d6e1bbc86088a111521fdc3a880d90186548c63f858b18dd036642b8d730bb2056c80040c390ae344467985d9279a338a02ec0310dce01b41c2805d0186198c06c91b481870e141c58389006201b411c83a70c9e1b9c02e895920ba1c348d491b51116225433286670fee1d44061959b07b203940e182f3091e09f409a95231d0651ac49b85650212209a09ad21919d901761c4838500ba2e540ca870d111622543fb8751026906561da83b9187904d632783a704720a6c1c491b50ce619d409a9523264e527449c893b14d207540e99230826b46d433a91a905360e246788a7f187a25744ad8551250101765748e351a2a329c02e8d7680db0e2c018838500da3d0409786b70dde430433188a1114a1d7c42b8697026a1764800815b05fa2cbc5b9893d1639056e6a58c55127a331209acb97273a35ca097ce370b1637fa036c38b00620e141c4806d01b3217c2c5890680db1b9c38688892362222c8da806d2182036495585d9133604bc2c5850119c25594636412f912a1d4444587f719e2352463e897b16e103666fb86cc80db50fc38688950ea2030c1ec82fd148e2c5c0368b288187493c87788ce80db2db402ec5511f9d01661c58de880630e141c58059000e00c436d86cf0db221844f993571d76420425684851bd100de718858b1bf100c602e8239074e0d7c09a8059070a0e2c345812f02b600c4213803707fa0fec03684850932168c0d48f751ed100c602e8239074e0d7c018838b27e20e1411580590d160e240038f41079a115c22a82710a7a189c061865901b21cc422e88a11146219c3bf819522fa50446448aef1ca2560c68c41959a222b9465195831c91056e1c2838b00b22312097c38b070a0164439406d841a0ae2018c05d074e08e402c838b070a1c049bd806d06be1a2c018406d8e020e2436d834510c24c7c4f9405d870a0164003822b07160e2402e83cd1e8204bc1ff838507160e2421b860f06ba09dc139826b295201b207cc0071afa31545a09475198901b607c806c825f0e141c58059000e3d0402e8277079a096c2de835904d608fc1178217032a04bc11540f9a8422a5c21d82fd01f242d2097c6e3145e13d431384f70bae196490984570b1a101c39a92ed0bf500c61c486e306b604d40978031018501761d48385071601640038f410b7a0f341158389088e097c1378271052601741af83450496056c1ff826328422a5c21d900905fa03e60b9903280bb096c1d486e3025e01740ad83ff04c6116429f80f90cae172a223c38507120e2c1d48059000e3d042de83cd10c20d7c09a812f145e23248be9421152e10ec17e915e87ff15549f888d080bb1c04ab5845700ba044a131d12f16fe438a0cac0070f92247473b8b97194635cc7eb921c81f303e40ba816b202903e6811816d219501661d4819500b208e41af822b1e8e1b3c32785eb01f23624314826f124e54b413140f9875208e41af80a5124e09bc430405980b209ac13b823f075206541158459255a189c34186810fd238240dd4059875206547a383a9032a0d7c02c827110c101661c4822b075206541af824b068a1b3c36d8059136e11644f9923b1f6a115c34183fb0f2606ec4c8889e80b30e241d4835f070a27cc341868108ae016422c81bb01f226440f8406da27642e48ae903722a200f40368756832b08ac0ca8e2907fe020c138879c87ff08ac0ca8e2906b60d7449280c30dc6193c2f5871508ae0ff41fd83990d02187c31043c39bba162c709419586b60d742f5862f0456183c1c4838b070a0f341e1808304e2163c314870129e21e7404a8097032a205422343c3825e04d438a86e308b215e422b842707860ffa2bcc3850af1111e490958c8877072c6ab422b87160e1421d88fb088e0ea41c5843b07120e141a685bf009a09e413b8271124e1b042d281bb03d20f340438053123e44c48b7915f227e422c15181f50bba08aa360c13501ea1694043841f1d9a247c40745bf8716169420f838b08760e241c283cd123e40ec8b7844922f9123e32786c08877111c1c4838b091e09dc13883a9087616fc02780871d76189a21dc3a9009a10ec0dd835f1e8e07a47db95a8887703d421d495f8cba380a493c3a72609123e20f848e924b17ac12f95a2891f0e2c24785a4923b35cc1dc8ca28c433dd413d4579923a09ea1e1c5eb04be15e431089c5078524768c286268f931f2473b455595de1974578444787120e2c223804d04f209dc138834d0aaa44d484d9169228e011405f82a303ea55ea2dfc86106bd154e2df855320211e4e1d4879300b251b2223c38b0712111a13acef504ea247248fc85f2186104c48f49219e86) (q (ReplayFast.packedGroup 6 0xdde7d28faf006a4ebc0c98377071238e4a948b708713162c2a58ab486ef2ff48728b050bbe45147994367a472491206cc41d083626bc06c40fb910203ec2ad4363a64612ba11fd22121ae08fa1afc1eb074a433207dc0fb0b890d76370857d0da21caa1add01b00290d161bc802a85273e948ef8134847f07ac2188ef2816354843cb8537155100ae01580b124cd03be13e8ee6816300ac8058007074a1d040f5823f2a32511c62d402b81de002c058900b000e1c5c01a8f2b052627fc390802a83c7237c7738aaf068900ae85183a50dda1c3444888891be2308432d875f23624474750865d288e0f0434a81e31f8a00aa149c0b12016001c38b90a30dda1c3444888890ebe46c43768df10cb6361c750865d06c60f041f38cd881df3714058d00b047e02c43768007110212c47d2891905e62fa2058c0b1047e402c00383a50e8207ac2ad85a1071a509ca2381ca81631b8407786550526402c003901b1f220054177831701610a4e07783ab0caa1b841498fd3000d03be805800703d61d041d2823f0dda1c2c44587f70fc2002c0778fa506b647ec1ae811d24a606d21aec3a5288e4b34677435b874a0d6a077c00b047e1bb4385900b000e0e943a081eb11160d741ad8f350fee1f848fd811d0e0e06d40c9835f25920eb43d782f301de401c2588e5f0b4611ea1afc00703d61d041d2888b0fc20e34a23866a86bb1fdc5e587f70fc247ec08e81b503264c6c7d7435ba88e2ff211fc35b074a08fa1adc6510dc2341c368914c86b3543c6694345853a2d6219dc695273a159a03ac711111620dc8f288a700ea538c2c584e323e2375a0adc0a3014a3edc0ad43158e5606ec0f2874286170cec2b585511b3d03663708aa50bce48fa061ccb3164650049ce405d8e2222248d888910ebe222c43380c300ba036215cc73d2a290a4e3a0951484ff277c6e04263833e1bd212fc58929b1096e37683371e2d002e1bb800a84af20fc291424b8182021a120c40f1161044e01c8113021a14aa11fd00b000d08e6890914920aa43e48b5836722fd08be88d91152216444424f902684571c0c1328dac81cf039c5994195906a15ea0adc433012e095c3d0803882771e2429b854d1b5501b63848197152e50840e5854728a2198c0364135a5ce160c6f14109895a50d207cc663273903664538db119e1030e2dc8d4680bb229c9ce8b2528a22db202cc4671a5500c665d85871969006e2c58ce8801700c400d800b13962b54a0c4031870a0e2c005801b0482402c0038f41229a1b64328930b079a0a5c120853101262484480401b870a00c4005801b071601747a0403180360e141e6800b0062194c08440318716030c0188c6f07160362018c00b00360e2c06180f9006216c409a83370276074402c83870b1a168478e8143078504ee19b86f307b61fd4016857f10161594250877f2b060dac09d878c826b0e2c0618ce30b1633ca084c6e30752553c39e8b932a2a005412d92e104f21ac207cc0310186006c2d8800b07120e2c3718a81149a237453588d9066e1bcc1d4954f15de2344a3a82810ce219bc3fc87f717921dfc40482fb06d6234c1ed40318036002c1c58385018600c41858d628063006c0058031070a0e2c0618d731682315466283370de635f407c85db05021fe4790877f0cb219a41b493031af1030e00d800b070a017600380318e2a192c5c9401b870a0e2c439838510f6002c01891f704fa0a6c1c583850d220e2400d805d1a16326c5088d6b15ba285437991ab066e2f243fc874f0fee1dfc454880921560dac904921d07b60b6409f84a1298101761c28389001600c48fb827d0036017414d86910dce030c0848135271646ac19b87f90fee1dfc404836b02d60f6a09ac6e714c646ac19b87f90e9e22343bf88a9252242ac1b5921b243a266456c824f0272163432c91d9159104261c4876514ed030e44e9225241a128444588950fee1d441ed83d901ca0b3c18387d501863c2c1cf89310f8d030e61a895112a64a0202eccbb18962a34373948f066e543c6a687f90e9e22343bf88a925220dac1b4921b0e62017409c824f0b1a3f7200dc38b1be600c400591f7051e0e9c1c283890186006c97d938a80370e241c2801a81870c6c4ed909f113a16346ac922705ba22ba018c38510f60e2c6f9838b070a002c1c480310a7e43743f7938b0036042483987792522266caa2888b112a14142e080c2821319e42f5925a80630e141c4813502b60e241c286e70e1e222c084909f112a1d441ed83d901ca002c3fb8691113a489425081c3059e23cc018858b1c4633a4955897b24cd00c666c8c65006237b2084c7f7021234c465d8a8d1896161444e9225291e0cdc1ce84a11e360416082878c82131fdc0848d590b1213cc6218a251965056e373870f112a1d4444487eb192a50541ed83d901ca4beca988b8b15ae28345078deb05ea074c44e92250b0a28aa09ac7ff0015042613f85891a59030e3fb875112f633a202ecd672ac22a42018c97b2555002e1c4838b070a00c4120805d000e002c73f8af11afe32bc68d80c31cf6487445088a90fee1d44a3a83a911de2e8a061cd1b195e1bcc2f19367174651d43fc874f0efe22a4ac490ab28c60c54729400b870a0174018838b0016056c56a80071e8204d40ca80c30211056e1c2805d000e0e2c018800b1e82) (ReplayFast.packedGroup 6 0x50626d888081f703ec5f48323062200ac1af809f9e6a027c4c58f2881f704ec07d813b0f5e0eb485283af0976397a09dc13b028255044e786590bea0e940bd8653063e32b48da8891075a41e4a0b8bfd18b6289c33f8f45065e06842b48d12827717d41d2814102f60c7c39f813b03ce160413f89ce83cf079c39f831f0ca651e209dc38d0e2a194c18f873f074a07ac3d786870d861ab409d831d01461ef209dc13b01a50506130814128ee0a1c9338c2104b64ca412f8b68850f2ff4994828685074ca4592414184c20a0c2fa926d0dce32b493388890fd605047a283370782196445b930306d105063738141135a3bba141c32517d10986325873f064a098473086b104ff19f479590b684c30c94130873f1e56079c325947884c31ebc5a583a50c961c5468386c30f5e225c2bd425da2ea185489f425b8dda44742858eee847f0cc44914239934e268c9c8422f9d5a541442a41f38662530a0f1d1b10fd626620afc6592a4d05665e98155a6522cd20a9c27d28d5054607287aa829f192c7aa413b8c960b9c0ca41358822366a099ca4f287104c62c086a909aa133433e80d2820b1bdc52f40ef876a5672076c067126503667b188ae818719b457d409f9e6a11bc06940758782096a036c65d090101863318f6480bb128408240599e921d6a015c23f06bd00961d58282804700ac934802300b20eac1a28709004a1d0c0304025804600948058059109246dc11a4059868a008c02e9371261a1a1402c86e70e1a37c432d87191c46222c44885b310ce1d7c0f1913680bb00940118345005601b480580591b8a1c6406c91b522e60ed4357405980ba161c2c58df10cb6016453a8cd880db008c012841d229a402ca6f86d90d9637143708035030609fa012c3450e12008c0398743201600941d580618506371202dc0a5224d0096012805d0e2222446f887190b16361c3af833b00b10096384847f060a308c1c4937e80470fec80583450056002c3848023004a016c1d5806127fe01b4a13819703962a5c32e944c80db3dec20e951d02aa277a02dc025068a0fec015806100da3e7c30081351f4a1b9c3318ee5236a0bf41da805a80c30d1480583fb004a008c01581e5013e1b9c386889111121d7c8d880c30b1a2e642e884b10e42018423186d70bce498424281351f4a1a5439690c080c32e640f2841d00c2114c0a8807481871b9c386888923620f948f291c3268a392c453406183ca018204fcf9f013e1634914409f826a47c47d24061a9a61742012c0251ef600941d583fb0046402c005841d02a64ffca8e89df006a0d1434291a3114e162c3008293076a5002012d00b068a0fec38888910ebe002c02e858b0b06018404f8465004a2d5c3008f3f2581027e0618fae804b1b5c02e858b0e2222248d888910ebe222c43394b7004a064c6708bff249234e2030c3fb20160d1402e87111116219c011841d026200d403087290afa01d636b864313bd018680583fb068a1c44445886700ba002c01581310e2e160c2c586e7004616c403080ef27fe01d439085ff01da027a098c5830b162d5c7d08135259a48b466b409f883a106c4d785f5226a426c04f82971352456c01a82a116ad027e89a81f304ba027c10a829522d103be00583450b62402c1fd80230dce018403a841d08361a148d1857d06ba1b5c2f485c9292e4684396829280eb01742c58711111246c4448875f1116219c3fb868506ee030c1d0866323be51447729123033648b469b406180560d1480583fb07fe01840f284070e4240bc2e8811d0b1a01d2030c023083a3c3c805802b068a0fec1ff806113be15f2030c1e5006a04b409981ba80470d141fd900b005603bc373870d111246c40118da9027650ac75082c1076a057a011c0230756195414d83fb01de402c2d8802b0262054c0ac94ef26be1b44030804d045e053c22588c6845f1a147d281350cc6477c99c819b2241056600583fb02a603bc01183ab27fe1954805802b02621b9c3868889107a22443a28685080e377c8f394eb00c201341788b8124424eac0a785c906c63dd415e827d1f4a04d41d48ee7074d054e1bf802a82630eac32a829b0d0a16c41b086e10e2e00d41418e9702a6377c0988061014a028c0268e911b7212140ac85c90b4647447ba80d3057a0984173823922261494117819b0881054e1d58655084d04c60f283ab0caa04c41044023868a0fec07786e70e1a22248d888910ebe1d1c805800b02a601742c582ed01860e84a2886631a5a34dc0118d1c85db376c7008d8f254e37f2098c131217d054e09d942b07124e74a1740ef868a0fec805802b02a60e247cf82ed0caa0eac2188aa106164ce417982bd01de04d2176c38905da48a41fec58d23c9054e01583fb20160d1400583ff0caa0eac1fe94ef0dae17a42f3815300c24ffc05287bf00710ff67cf83ab0e0a479c21894eb28da0294026842107fa48849d582f10a4e17245c0443182a65472213d4ef0bd2277c052806087ff01742c585831f3e3e9430092cd14ea335a012c0c307420094a288d3685db2a84176830b270250da1fdd00b0e1219444b0807287cf11b42ea43e59f5e486c81c91171b7d0ea62c58585281226242268e06874f36346fd8de5242237621d0cb5d19ba2fec79f8d348717179432684c50cf64e521c4c8a70a9a149206cc18301b1))) (q (ReplayFast.packedGroup 6 0xe3c6f9837900ea015200fc01f0342016c445811b1be60eac00d83b52b3e074412f826280b732b46f9405586b236ca00fc01f034100c645081d104bd007e6e28465003d006e103801b19b1007e6f8801f0cb6015471185df0702499c00580350e32060c2af805b1b0e08d46d9846d00621c4c3a387490ebe400405d81050c660b6ca9b8697155e124412480fd0b6a03a42ce823880631bcc4528ea107820ee4018405b886e015400f86850e320e04005865b24ce308401a8e2309ae1bcc19785df00b613cc08b8db308da0cec2c684bf1106173c4814117886e135c00586551ef608f49f282090726467c02994eb2ada055c2a984b680b7388c21b805b0caa3dec11e820900a610ba02dc4371b66107c1769493231a12fc6e383391ba5015637d801f0016015410686290dae17bc2f6956f018a0344187805b0b5a0e4c8fa81f10e420ddc05289ec80b7106c2424055803e0e04005805505ba016c36d884706961214107841a80b70e0400f805505ba060c37d86df00b6045c11d8dae822f016c1c0801f00aa060c9b386fb00161c5c36f865b1b6637c49338c210bb61bcc197865d022e1b746e084e1014a21fc3c282bb10ea228443482f30d324e7c39794110b6a120c698411785ba1b5c2f68d85090a02945db841a80ab045c02a805b845a4c0202ac1830df61b7c02a85ed296e067c01c8db7014a0aec187958104de189a02ac3ab0e2e1b746e08119014a08ec9d18feb00aa0aec02d956c822f002c08b80350695045e37d937a803f0e0400583ab0e2e1b7c3278fd3030611bc37d85eb1f6a11dc00f857b098a1a0c77684010dba045c019822d057e26941c993ae803f193c00583ab0e2e0a3414781171b8208ec00f41178696045c7de811113ce4d3a00fc3ab003e02941a582c50dba269408c81b688ef060c23d8f75050d11be005846f08ee0a1c23dc23b045a0362143c64f07560b1415f80a5050d11de0c1800b05e611dc2708db31be2499c6108e230de60cbc33185d90c0d11de24284731ee911be2c6846d9b6637c49338c211c461bcc19785d91fda470c45088a910ae21fc3a890010a0212246e38d2b0b863dca233c5db21a61ad479044658342188c38b8dc488c70bf4971438b8716214222ec7210756028c93d904c889b0bcc13e844086bb1b841ae43a18742259a225c00b17f9034e25280d2888f05840ae90ec8883194c4764433801625fa218c8391f6d10a644784ad0ba50146028914c884f47f4134442382863cc478e877f0b1a202c74344218de60da4a2f9208883b0cbc1dc920687ff091c1b84359847a008a158c3b52b3e482c99491b523521d7407281c305aa198c93c424b8d32120c3194247842e008a11bc6f32a7a0da20cac5130a3a43da00ec01d049504b63288195240604b423e847710a2402c255838b0d560aac028412d832a0d6436986ab0ca2480c21487370c7615f4a7982b10132107411b83952a3e04b48ee42378ca215f412386f5046d0ac620e8651032a0d64355863b0afa3ffc02f920309560ac404c86e1137a0ffc2d6856e83c307845e7441d832a0d643558651240618ec1588eed01320b7432891dd0af9106e23c84ab0c4d0d6620d835905623bb4328920301324da220dc195229a18ec94482b1004637ca1acc651083a15f4328920301320d6420d441d8ca2480c36b85e5270a15ba20dc56f07ff13ec8ee4359895202641f642b1832a0264328873d08521a9c25583ec832b19440ca8291a4c24d1c999419590a217940ca865113ed065680585e50132194426990b7106a0654158805084030b2c100410f837606dc08787a4849b01d400340ad89960d62028c0ad049a0a4402f805108ad098e0058c20840f161c30540ad815a4ab41488097040e52a442889a900be0ffca4187230e7e471c06c8263025a1dc43de40ad840e3bf405686aa85230a4439e83fe8523081ca548291018a034426c871c87ff081c1488efd295219f4a09424d840e002c12642f185e2470a0a9c6b902a6558a1fdc1d129390e9e10f83a687cb0f3400a43af843e213a1d4c21f06623a221d3c00b17750e86870842282e70f340b9854310c905ce804817302ce40521c4c4a70d190b4640c8a2c83fb07f41688ebe86ef0eacabe43738b1a47aa1b1c4a728690d7638a864d238102b6056863d0c7e522a18ec4cf0e7a0c721acc64b106a1a9a18ec31d19fd0d162ed865d29250a562f5829481ab0d1c06a433b8bb23fb48e291ce863f104c5f8431d9342497a185c21f0c2d0c163a5850c85e34bb480042ed882610442e78dc3097e164c7f642c19842087c0d041358bea4d6c20a8134852f1ca42bd40d5845a035214acfb70c490a4e8a28bfc850f0a3c06c427f8e2a180a130c413082234aa096c01f033e04b43f4425f8fc21fdc09d410982120e6203ac00b00e9036616e80d884b71b2487841e7821a4eba09dc26927864b2207dc4d1005501d612d81e7027603ec1c6825f271601d42ab8549279501d6656888b0fc247ec7e28abd19d2059c03a425f995a22243f5888b0fee0a6c1ea825f1be2499c2c4858706b2334c1e08545293e403a12fccad11121fac8d888910ebe222c3fb87e10dce4f8ca2a86a31be247ec7e289d119d217c41e0949f201e543a12dc0fb1841079e07d8c212652068612f87b316d103ee07d831717d105ee1b98eab0369) (q (ReplayFast.packedGroup 6 0x1ce4136400f81a202440459183002a1ce40449095001e425c2e885cd144e4234289801120ea0b944c584b680230244045908d015202dc05980b5110a005a007c08b012203442b883ab2306005491782b3055e421414d8011211242340458091212a003c1069074801f16c4048808b001e066c83740118dbe046417383cb0dfe18da007c011001e024404581e90b8e000c8499099087e287a068c3ab2306003c046808b01a206dc83381e9041a418416f800326ba41ac836876120c90b7e8c1873905331734970926109f215ba136d3ed25a103468c180d10aee15d48df8469022a460c39c8015237e188c792820d24de022c23c84030c5a2564136829905be20a482f42df8116145428e908e853326742c589c684db41dc84e86152121034691e9220802b0244045808f0e2e09b400a8ec509763b3a00ac26d17be1c5c0d282df22860a6400a80d1259d0b7e13692350122023c7838f8d05be502c7c941d9897e002c0ec42a78e720694a7b83e70fa5076680c839303b23b2426541d9a042076409284af0b1625120ecc08b011e22d445688b320a21fec0ec9029054e233409688d6899725a446189c7129241443fc877f2b120e0449544bf871e12ca25dd23d244512de8c188ab096e260c4f089d9132e2394208877c896f0244047858b12fa26ac74a89b0896727bc2c589be895f2a2c82844ad80162f4a255c00b17e112a632c858d03a20bcc2f9805787560a1c02b80d8893f025c04c80c90196210222dc3512059016602c928c85773d2480041cb84d247ec5844197912e0aea0c8c00b205902c60588191071a001a0c8c37f0163006c384942701621b9c22d8f61025a072c32e8191152e51340cb445b803632b4448875f1116219c3738709153a509c2ed8eef080e121c03694110876196426792bd04f2116a247c1b52a123c32241c0411fc1120639b865324b911fe79c8bfc88fb002c605427f875609fa23dc309099e09e422c439580160e52236c46d14dd11de35a870c88df1bb4812446d8b1629c2232c5b100350ce619c90c0819f23d432986df0d0e0eac2fa8471019e107c169804d2349112632e939f065e1bcc45087e110ce21fc8fd863307f2040c2818810888f0f049b243afa54a0eba217c6ed26f109661a4825880ef112403b441b838a53fa0adc64f02b507be3a081ee84eb1cf413a43f7877246a20a2c6f902890e9e9ea83b50502536c2c694af032618e424d43a1a93a4804ac4439b89e61ce47714387876a054a1b9c6ed07721d72098ce8f12520e04497835906f204c44a08cad111622443f0875f022e32c459082fd273a0a4432c9341199d0d2e12394528677162c62c407daa82273c253807c83fb03940fe43398bb2198c45088a3114a215c3c1875f200202ec21c8694863b1bdc331830f87724fca176c70d111622443bd875f05c7469c44d939c85bb0f0408242db8856111a160d00110ae21d442a91b10cc643047b791c300c6518434b42918cc64ce212dc84b1d5d08165268b07024a2dca0d8c2c1163906be2f980d883573b2400d41919102156c258837283173b0400d4173803604b6096818b02630e04039412d82621cf42ea86e10ca205cc15c83a50e2e2e4c09680350e7a04c426784cd00e64d0c7648b9f09320e0c0d58e8d042e09dc0c8855304e61aa432c81b10b1606ba0d8ca53150e47fc52e41af950a29448ff8a5a834f162c55d417382e604c41c3417382e6062e0988cfe82e7062c328873d02e6032c2d7418b9d9201ca0b9ce1f27be263a098c1310ca21cf40b985c704e61ac20b9c73d0b9a133c039865105da04b414881310e7a47d412d81b1064213341718ec9099e171c37086c903161e6435486ff040a528c13b839302ba06bc0d38173074245f416e8fa882e71a7c7d6817305b50bb6328812d0e7a4a2442e89a124550b8e39e86cb23e904c6328873d1d1a04c4267807282631cf4a8d865126ea04b4098831d00e504c606480cb0d1d04b6096873d0eea194409842dda076110c8ba42dba2fa44248b4919b2136451c87b91952342036c24b81950f2904b609687752232282a160c3a71945098e0e783c8849317ac486423b80162ee211ccfdf0e5a097211ac04d021d08b637090de84333bbc5fe420f90b206dc07885d284134b7c00d42078fae294a0f8c25f1115060e37482190c3105fe0708eb9007e1f3a05ed5891e3e02f209bc53f1fed00ee402803a80ab031417183f6807b00f402a4077808201da02dc10d009e05fc02d411b865e4d648fd405b801604da02ac0770eda1904502401f9df23bdc395401b80aa046c00f800b1842016c93381831be20bf4971801b0016081a00dc01f00aa046c0c18df105fa016c933865b13d6006a0c1c00b1842015408d805b24ce0cbc00f81f1000e196c0c18df300360a047b687f90e6e2f246d9832905e6194494586a9042e19648a685d712c507c602d92670016308402a811b0c9607c46f98737040e4b8ca6b91fe840f007c14d82170582402c6d941f18016308402d9267003e4ca41b88db30343085c805418380aa046c00f865b017a006a0abc6f70772198c99d405b8016308402d83811be5016e00f870900b5015600f80550e12002c610805b80b6006c994888b1b661f8408bd5a70045041614080fd8cba0e6c790874f0d6622a47504055871e37ca00fc01f0342) (ReplayFast.packedGroup 6 0x806030814f1a9204d40c5c3811a95060e37786630bb21c4c3a38ead0402186209ac6630bb20d84656818323e20a4495591b5112208043a3875f1f1202ec99b849101d20ad2030c01b1a56062c6a281351a3e053c6a48c45097255e40ac8d4b00c20d941c98ec9150e34f429a82da80c334ac0c58d45026a347c0a78d4900c221dc3c1877f188a1bdc25c8fe90b1a198c30e86191a7a1ae48ed836c832b569c5e94159826a347c0c58d45188a1bdc386888b10ae34acad281591a85062e09a8d1f0412352c0c58d4304c2065459a9321095906560a78d490316350c09a8d1f0412352c62286ed1a5612e448c82f304c23bc410b870d111246c400381950b1a0a1c300418b895a08246a583ff188904d609a83331a960fc4a8f86cb03150fc60058b3507e2351c0a78d49188a2f4c1978cb510be04121f8c14f1a92002c5e981350666352c622900b042e4a2c3ef801b23624b7c6a2885f21810cce09a8c4502b3008c10b800b06e22f4a09ac00b02b2352c62286ed0e1a22248d88bd3026a065642f921a826b350c0ac8d4b049a053c6a49329166a193c0ca8d45188a1bb438688910ebe222c3fb81350d2a1964396952504fa208465a41358b1a05646a58d43029e35249948c45065e09340ca8d450bd61bb438688890fd634ac00d89650962124c25e8b99150e04d48da8f310cb2496c69e4135878a0f1c39681352ba106560a78d49188a1bb43868889236222443af8965266e470c8608291092603a40e783c5001604d49578bd282b305641048d4482b305640d58d3c82b331140058bd3065e053c6a486631a86176437b850f07262a1c0a1815928e61e2c2888a9482b325940a78d49188a350c0058bd30a1e0cbc73e815d007a065420393311fd9053e00d815920b2347c1998d4b025a350c0a78d4504c2266a199c6df223e05660968d43166a002c5e981551a96053c6a28381188a3b241c9832f251a1bdc69e8a870fbe050c3f5885f06d5055600581591a85053e00583211a96006c0968d4317a6053c656888b0136416459a414f8642352c00d812d1a86347c5e981550642352c00d812d1a861cf418d814f1a8e0984a8942a992f64a2a152c26506fe0454a9542898dce0bf417693a717f90a0e0218022825304a414c426384aa33aa04ec09d164109561418bc2813b002c668892926522efa021c21707e21f4443b82e30536098c13e82a505520bdc17f8255042e0fc445186e70e1a222c3f0835106ae1ae41998043013909561bc821707e221dc34a865926820fc443b86e70e1a222c3f0931d266e32fa04ec3790dce1c34448874704620d84349848b013a1ddc3b98f8904aa186427e934112ea4ec41c491e484c7085c1f887d110ee0d849ca86590d2e1a5417b82ff0dce1c3444587e106a20d5c19982630552122c021809d0eee3e2412a826b2271098e10b83f10fa221dc17193950cb21a5c17b862f042e0fc445183610dce1c3444587e1263a0d4419982890f9620049d8826323c90fc6194888d08ee0d42006c00d08910ac600682b087c300348f643cb801a4a021d3c00d102d0e260068754870700349e440ed801a03b21adc00d0ea501960068064863f0034a2c42e7801a4e6216fc00d21050b5e00683e0858300347e042b5801a3a7a159c00d1d950abe006859882fb00340be42a7801a4cf214fc00d25b50a660068c9684eb00342d4426d801a1ec2115c00d0f5107ce0069230826b00349194133845607cc39e81330e2a32b444587e10fee10cc10f82eb06361a1c1d5884908821b0c13e828d0d5a2354134894d023a064c108413383e6058409a826d001632b444588670fee2ff41bc8845179e2be40998be7074e2efa136c135045607cc10f884505d504d60058cad111622443a3897f026a051e6158d9c826b08ac111821b043e219c42b85db1f1604d400683610cd24a1495891b50c6a0fc416b8fc7028e1eec08f92c3240a4cb2115c00b12fe32b4a29888b0c56049466441f38016085c0f9822b042e05842fa800b04da32b4445827515f24d845a24275a6523a4a136c64b0e2a0a6c343831b083e1a447e58fa704ea09ac75784831ef908ae10b822b001607ce0f9820d911632b20f9c85708fe3ce431581251b39012644986850712129c024959683b3549409741b78caa1c541ad41a9a96639ea0d2d5590337104418f4119843e3d2c94540d1983604b460c40b78016306205acc1f17124ca472e40b3804637a2054c00b25b1024604882a105463e0a048cf59053e3d72047c71f0e4e0fac3fe408d8d76210a045c1f308b502263798f2e807b00341604031806215fa006c00d007a1c34373800c807b222c00587f7007a2524828890e807b1fdc2c5890920a2251200bc247251500563f99326801b12cc006801a801f049420e400d897e02a400680b3011a024404785b10e7207648c183ab002a188c917800f056a005c88181a9034a42c488782a722b2175421b8171007a076c81887ad08a61d64aad9156802f460c39c826d230600541d5922f056a188c046808f006a005c2ba85a107064324880808f011a4b7c3429105220e145c453858b1339005e39c9183002e069414c40178e721742007d183002a188c455808b011e003c822907d1ff6005c2bb8575237e11a483f811520b614744b789f9129628044fe83b50cba119a00bd07d0023))))) (q (q (q (ReplayFast.packedGroup 6 0xfcc085804b045d04060d5809c817702f404e80bb026204040b9873712520e4c2388183033a3ea20c1c5d907820cbc37795830b2e050c3f687631e3a1f843fb956511521674945882109da3c0410d82d50cd2052a080c0bb02620f0419780bd0dde183c4a086630586022445088a30fc21fdc433877f251609a441086a306d20dac023810103ee094c0e2801b0306157c20d814b0f46177c7bb827507f255920c1c183169104c605e82eb017604c44a086630c1e33340c1c3ab001a027436f873904fe060c9174131813a1b7c1c9838f11b611c4658865927d6447caa840bb813a245405e80bb128204c404e86ef07020e3c46d8c411f5a19642bf8f0103a222840a3c3ab04bd04c648d809c817702f404e8147161a0df405e814716420ed405d8130828f198c348860f001a027436f8147075609fc39581838d0a40120a3c09d0e761ce43918ccd1daa00c633186ef006102ee2ec86631e0256ac84395791142228c45280e50306170c42b87830f86400405d86bd0912503a05ec147017a02740988e7d06622452100c2fd129d051e00580bd0267051c5d440bd840204cc494800b013a4edc05e422f89120f82100c00b013a04cc494831d12821cdc1ea85d906c2003408c82010cb219a43548bfd0ae619641e6826f0471080609989290bb2046400583b90dde487499d822f11420a743fb950f177d04ce37781731282198c1878173128208043b188a9058604cc6584201813a071c099820108e20b040d58fa885830cbc1b08fad1e6108061c9809c838f027400580bd871e2f3a006c00d02661ca438d809d017a20b43278655128224a40058bcf177e2ff45f18201028e2ea494f83010cba0ed43798337273e022486982371142071c0fb8867284a0b0422f9410840302f432a800d001604cc5e78bbf076a1ca404e871b105a24a44a0945d17da4b7c76840bd840204cc006809d00162f3c5df8af90606192c1c08bfd17523b241c98fa9017a11c2181c133001a002c5e783b5013a250417e83d9100e46c4a2892df17d908060058ed1001b003449481330402347439487210e363fd42c5806084031ca438d800d12521c847fa82010b162d14394871b001a24a404e933f1282193417e813102ae4a7c69192df1b75080639487210e3600344948ff5013a4cfc4a0864d1b1a2d0c17e929f0261003609982011a3a080404e83031282192c6c6800d0cd20c846c5400d840202740068b43043e47fc4744303840200341818b4280630ed401894508607087c231820111d20272100c00d026602741c0858b072611c404e8b450036080462c821f1d921f140a18fa8801b003400d429782860a0a006c00d028f0e0404e400d8e52027438d882d1282193c099814718ae36344bc8d1d065e19742ed939f077247fc14188a11152088c10d87e10ea2274c0064283a73e517ca504147828e0a0c394809d0e3620b44a0858b18b207941518cc8850711c4394809d0e3620b419d8133013a0a0c2c5820085070cbc04e82830b1616147d4839b1b290a0e39081e18772108a0a3c64f0b163672099c38f013b24bc04e800b026624a4656888b10ae051c5fe81a51f15051e497809d026624a480e932905d61b9c10b8929195a22443af888b10ce215c0a38f8b03c23604a4884871282349c44c41e1995a1b9c444892306622352099c92f013a006c09985f507fe04c2099c00b17fa04b44a08133029f1d041d281eb288d04ce005835915f22ff4096894127022f3a04ec92f050649b41bc892f026632b444a87511282002c04e8bcf03c246d48d4934d2b360f6432c858d15f2074417985f300ae2f9a04ec92f050624a4656888b26521fdc3f0814f013a2cc4181920b289a0dc42f5827d0cb20a5a0a7c14f075632b444587f70fc223541b8d59f03a204ea099c28302661692181c00b125224bc4738af9169a027459886e7056104ce497828300360c0c65688892362222c005864b125204cc23881e505d60eac1bd892911aa1fdc3f0885706e204ec0a7cd1d0b16053a1b8c1a5179e07840a985f682770ed409d4303995a222c0058929013625fa141c92f00160c0c1f8828300e62502141ccad11221d7c445877b0506008c10b82e306e10fc618183610bea04c4497800b06b22be21b8c379179d0c0e039830312820dc44978e8f05fa0dca1e4c06304210dc6497800b1d1e008c10b823d06e22be2181c92f00163a3c181888b0fc20f24011821725163b421e4ce8f0046085c945835d179d0c0e656892e85471bcc1e0825f1fe5036e06d82a30605090e121802287173c3c9ff436d842e0a1a045c08b20590cce945931d18590146028838a85bf09748c042db839a0aca108d21d050a12841dc832f0ea21d343b183d907b64a2c8f480e503860b7a0cad1f31c19062e0c58d4500c24d9c0a7c01b1a8634ac1008d4b195a22443af888b10ce053c6a481951a7a1bac00582112922351a108cbd300c20eac0a78d490402352c65688910ebe222c3fb87e1031635144b592e91a7e32d4a298269042e04747b8827d051a25340c9907b042106560c58d4529ba4baa094c493039e04a2030c061070206546a18b351a964ca425641958402352c656888b0fc232d40058195004508061c0806083170184100818a84c309f492b40e981d2124c14c412982520f22100ccb50402350c005834b17a5) (ReplayFast.packedGroup 6 0x1e6393807f023a024c0da8079022a143c0844093807601fc0068ff70123150400c407f800a1c9c38f872500fe023c0c6801e811f001439386e3046901fe002807f030e06347bf407f800a1c9c38f872500f201ee02d801e80f3001401786bf0d8e4a84a40808e80ef3ff47fb8fd90a26006201dc085000b0014080803b000a00bc27840658dbe14ec28780188077133c00d4005800a00ec22c800c80ab000c15e403b8dc210dc01d8e9b000a00ec75284451d5100ee00284a2804300bc0488ec71d7a0a747614005800a0404264801a800b3abc080803b000a008421b802f1f4e3d9c22b8fd901c200fc03c87670ed2498c97b83f51fca4d1c02a8f67005e3e9c4ca80f1017e3b5a010c101000a183c01d8457005e0dbc13d802104cd017e40e8e3a807700ec0028ffd1f76073c7578f67007e00bc7d382cd01c23fdc02f8fd880ab01547ca405f8886127403240558c5e05fa01dc7270dc6129401d80c101920e2c2d5403b80be00bc75780051ece00ec7e58f5100ee1dbc3ee805504f501de03b8ff680ab00bc7d38fbb07ae0b343cf80db1f2a3b5c172805480bf171c00d403b800a3d9c7dd8fd900760c342e384dc80773abc01f802f1f4e0b347a881c10076125c7f281df2a2e3b5a01dceaf005e3e9c070806508863fda002c03b04d61afc361805f0c5201fc01786e101261a147ec8fe51d5e3e9c7be900300f6125c0708615000a10dc20f40938d861c941b1839880ab03c4069403b88ae096c006402f9fb200bc0068055087a00ec7e5405584f23aba022c00d0dc23fbc21c81488077551c017c02f012e1c943618099098a1c9c04984370dc21b7c137827904e63df47578f951dae3d9c05782d1054200ec47c8361049900be022805504f202b401780d71d16031c08a80dc818f09e406b80551d160114056802f1c9a031c06ece8502d63aa206bc04500aa02b401780d701ba031c77f816d1e9903763938ee1036a059408a8efe81af011402a80ad005e1c9c0b4816f01ae06d408a8edc81af011402a80ad02ea05a40178f13018f1c9c371811503cd02b613c802f02163d4475780ad0b6200fc40d87b91e3206f408a8f3680ab03dc02286c30d7e1c7c36f872507d20e54ab680c729660152063c26f0d861afc31480c70b6209e421b810b1d5e037401f869107da0c4c85b848d1fde038c26340c7805e04c43618725296600bc02286df07d20e5405680f70d7e1c7c02ac99100aa3ed419584ff194a035a056c6df026d015606380ac808b02140228055003504c60588ff680ab132422c4045871a1b0c392801b03da28740228f75122e0dfc0034045803628740f6838d1eea1b0c35f86df0e4a0cac437887d122e015473d837f1e823efa017c26f005e1b0c35f8628805f00bc02286e10e4e1c7c36f87250dc60f8c1f48fbb1ea20c5c1bc810b04de09e41c681b11efa3abc32f836502de3c6400f810d294e4eba06ec6df0d0a39ec801402f8a1e1c9c38f8725021609bc7be81f5005e05841bf8ff705c200647dd801f029a060478c402f84f23abc139826f008a00bc09886c30dbe1c9432f80dd1fee54ec0ba852f0c423d4480181a923a90376022850f0e4e1c7c39280dd003e042600c8ff681bb1b8436f86e3084a09047e54045805e0424a1f802f0266042465688910ebe222c3fb86c30e4a52cc27f81ab03463b5c1378f7d05e61a5c34d84950372037408580451f721eec2c58ed2837309bc7be827d0dc6302c9948b6d055a0aac76b8f6719da03740fa894d1042543c43841ab805e042417986e11ce232b4448875f03563994ad08df4835700bc098813302121b0c39294b30dc238ac20c800d0a9a3fda084c6c3005e04cc39294b309fe0424792900304de3eaa084c02f0d861c9409986bf0d8a042429341a3855a1b0c39288c103070de403a4133805e1a1480188a705e604cc0c1858b1bf5060e37081830cba39c20c1c8a7195a222c42b8509274e37f2099c6690b16198c70041318d861c9404b80990192032c78a84c51f2a3f9434490030c6221b2017c279005e042e1398f66805f09bc0178325064e0c4c39386e30ffa0d847be8eaf27fe54bc7fb86a1271e400c7a882d901be05d442d402f864a0dfc0178101143a006a017c6c3104a001c0174101801a3abcaa3884a805f0c6c37086df0dc600bc45d8f6681af0c6c327849f06fe040406b826f0d8e1b0c32794b30d7e1c9c3718375021a4ebc18c813081af127c1b086c329661afc36381ad1322068c246810b09fe3bf4137837500b63eec7578f671efa3b5c79b80d728d104061bf831b0c9e127c36194b30e4e04040f48991021613fc15681b904de04c635f86c706ea0d9c2d3811482171afc7da41018636193c24f86c329661afc39381bb209a0ab427f82650529027637883c123f1003600682090139003600690e6817b0ee419783530fc2012e404804b07b502eeac883da80970ee43f68809114247a4798814507b20a1490e82d901ca166c1d3403d8a360b5a006c00d0176002c099400d817600340058bbe801b02ec05e800d007a05cc4a082c3114222a400587f70ea22be40e3823d0756548a01ec3c1066e02ec05e86ef013a24a401e81011f52002c1c98af908e2236c0a1865906d6517c780403d8bb20f0405e86ef1282198c161945d142655e404488a100d20944ab2803d0a02)) (q (ReplayFast.packedGroup 6 0x4a32009cde90076004c99480a8802701dc0b9803b002601e41408de9005e356c005920b183501e603b94c7025a4b5a01dc0770d2201e403f803b298d01fe03c807f075637a4656888b0fee1f840178085263a085c01183711ab5021603c800b01a201da03cc00b00fe0eac0098de9195a222c42b8079010a2fd42848c0480ff2c9c0178b371bd2567c65688950ea24c9c07288f1111246c481c81c300ee1a44a2682cf002619bc0f940139bd232b444a8751111246c4448874711161fdc1b086e700ee1a44017807f012e2cdc4788b272b3e4c9ca26903903860b3c07284a101220a9c75f926b0026080c0cc94ba812f37a4656807f00ee025c02880930c961c5400d932917264b6204bc07f1bd232b444a8751111246c4448874711161fdc3f083610dce01dc348802f1abe34045c3959f264e513481c81c305ea0bec250800b01222ff414e931c8127222c3f080770d2200bc6ad800b19fa306c047d31d0662014a03fc00500ee01fc4098687003501fe047800b00fd02461da946b073e1ae419f833d03321e9c93a8649045605f433b806b0c35023e1d580859bd232b444587f70fc200bc1b8860080ff01ec03b86531bd232b444491b111161fdc42b802f18362f5c5fe8c05076a054c9e68bf480f70d646f440779bd201dc1ac807f00f6020e0058c1a80f737a4373807f195a22443af888b10ce01ec0058c1f29222fd203dc07f00f6112a03fcfa500f6386c0178de900fe32e49d3830125ae01dc6f493a70dce32b444491b11d4222443af936d268a073c249829b1116219c80e821b292255544cf839080ff37a4373802f00ee0eac03d8cad11221d7c44588670fee1f841b88d5b1abe524469740779bd200bc03d807f010601dc0428b37170e1974a268b26810b37a401793291ab64e0472d4077810a01ec03f8de9195a222c3f08083263a34049d38de9195a222c3f08083263a0d3403f8b2705fa01da042c2471bd1020e03f8de9005e01ec0058bd717fa4e04580407f80fe002c60f407f9bd20d3405a82471bd232b444587e1263a340a03dcfa5005e18046f4807b00fe4ca43178083043602144788b27195a22543a888892362222c3fb86d52416567c81c9327289a072416a80e509423afa042cde900fe32b444587f70fc20eac1b8807880ff37a465688950ea2222c3fb807f001600bc5eb80850756193c0478bb12a462f12047c07b001600bc5eb8de9026a2f1460e944d010f099432c9484810b00bc0058bd71bd232b444a875116020bf49938bc480f701ec0058c1b005e356c3178de919fa00761da801d2415020e6f4807b203a32b444587e1263a33f203fc21700f6002c6f486e700fe306c6028ad317e901fe80e92d680f700bc3008fa30166085c6f4807b00fe020c17e80431d6a30ca041cde906b2514c593407f86b2002c5808cad111622443bd875f048e0b8a03dcde906b2002c1dc807b1412307c5c4846f06e6202c45182fb07b6487414281c309420b9c32082470f8a255c0b585bb2ab901ee6f483731bd20d6400582fd07fe2c0203bc02f17ae4c7465c402f80ee01fc988802f062e01dc03f8cfd0016306c6f483a503d61ebc1d681f1195900be03b807f19fa002c60d8de9074a2e0c0418e5503d601ec002807f00ee0e94aa78e5d005e0de4646402f83d601dc03f8cfd0016306c6f486e7074a0f0412f87ed11162284a4f8f23085e1c3c95b84471cb2093c09c802f0b1a19648ec8e3e810701dc03f8de0806732b444587f71e8a00cca87407b80f6396a03fc1831bd101e666b858b19cd01de03b835d003501de03c8de906b217d400583a500ee04b40f58c1f1712398c01d807b995a222c3fb9205278654a203cc01b1bd2002c1d2874103d6511c5fe834b1a0101de6f48023042e02dca2994c680bb1bcc1e092b7013a4c6c398805d06d501462f2805080cb196433181d880b70ee43ef87e12362202405d828480ab104c0064053912a1d4444587f7293a4c9c3da946a809f32340b98c92808b03940f9403b9a0604b467e40338cb20922017c6f10a2a1cca010c73d0035007e3258308803b1b9c8da920528a61d743338047053a1f0200cc0e5038607ca002c6c50e4a1c7c39386bf000a3fdc00c801f000a007495f80851fee1b7c2a3827120190066287852d003201ea00fc6e1083e00342ae8ff6803b001413b801f1fee006400e8079000a00bc37087270dbe1c94371803b0cbe14e46088e3101063d9c03b821f00aa081200fcff7003a001401787270dbe1c94371803b003e0b1403f810f010600cc29f94210042289c001917a8067007400287270dc6020c13887a5021a00cc9ff9237009e1c9401782c50d7e1b1c36f81131062000c1ba80210ffa1ebc3f7401f8dbe01e401d865f000a1c9c38f8725003e06b402d8f5102d63c6201dc03b003b0014393871f0e4a01140c6801f000a021c392802f0e4e014c16282bd01d6007438f8ff700ca000c2e8408784ee0012029c0050b1e0014022818d003a54d2022c08f003b003403c8005005e1b8439386df0e4a1b8c079818f04ee0624043801d009a014c162807f040a00841748a03081e01147e1407f8e4a1c9c38f801e80f33fdc03f800500f2063c32c87270e3e1c9465688910ebe006c8bd809301ea0034048801e81271afc36f86c522f612c426785270d2a10ea03fc65907f9) (q (ReplayFast.packedGroup 6 0x3ae0fd835a81c7214c79840e18cba0f6499d8809101a1acc433875f0495005600a86d481bb0c143f340ad875602b43de40db843e0eba036c86710ae176c0368f8a81af162c0c54005800a09fa068c0052aed032600282b8818f001418a40c1800a545205fc005223d02ee0028686817300146e040b7800a295205ac005154902ce0028110815f00147c840ad800a0ada054c0050db9027637c9568813304e42174071824a3f448a0401380161c240388013072902461dc86e7251647ec11194a10eba05444d94071810a0034038801302c2027408e80ad003616c46568889112a46c43a880910152501489583f7077248741678afd12160f6c25082fb03860e9a048c01b0b6215342c5809123660fdc2508098815b004c0038071001a021404e829b023a18bc3738cad1116222442b87e10fee1fac05691fb0336266c8c894cc815b02b45d68c5f06a61ae47c3409d800a006c0f28007013a09fc97a80a5015e001400d80070e2a1a1c376870d111246c444a83f7243a02cc2c68659035d02ce96c83c91f4902be1d580ad175a32b444587e10fee04ec61740ad87561534388858b11162eac3f087f706e230b204ec09d015202462a6858b0122474a054c22517590276003862f0dda1c344458889112a215c3fb87eb0ea20274208899b1f0e17f435c858b10be098c1ec8369253246aa04ec6ed0e1a22543a888892362222c3fb8857013a104c4cd85fd04222bec4bd8bc0813b2fc404d8b5281330ee4376870d112a1d4444487eb2362026457d89051ee60f64ab880e505ea0e9a048cbab01362c3a042c00d00e2004c0c584130a9a107c2c583cd120e45b2038c013001a02140058fe702c202444898bb318120ee42a692931dbe2274912888b111222542c681c309421fdc8d88751280a039416783a72626164460a80111d4601c45e34099a176255c023832f0dda1a8c3a8924323660ee444e8f1b042250148f484a1059e070c308825101ca0a7c07689f4812300140488161000e430c04c854d003631dc5b58ceb03ca027440480ef269a553c717409d8fc21fdc12f94ab23561c8c14e94c50ba10266861920d1116222444a87e10fd61d44a559251069e025c58a8c36812f0f6c1ec80e50dda10bc79186a3037e0b2c97d91b3113a024e25083a68123001c38a862f0536193c1d590c3012248344458889112a1f843fb91b10fd61d44a5583d9042e0bcc15e827d104230dc4aa821107923c8c44e825307950246002854d003633ac343801d1c5d0216009800d24ca017403fc00b0ac5017690688890fd6222c3f0805d053601fc0298c7724fa062a03fd20d112a1d4444487eb23622994465947f151e0a141e48f23280a0b2c1e5405da41a22543a888892362017453288cb28fe2afc5228a8f050a0f649128edf03860bec17a84a10b0e0e9a02ed20d112a1d4444487eb11161f840298061044231da009c00d00260e3403a805d00ef3ac455f405d80ea499402e807525ad017603a920d111622243f591b10fee157c00d85b100ee31dc197805d19d501de03a8053a41a222c3f0924a809f0014a21403b8b060042009c01b070a004c03a8bb30dda0034612803b0e1622443af8741074a07ac5fc84b90d360bcc5cd83ea807715641c68206802701d41c2800d002615346044013800a0e1403a801316062ecc00d803b0e2a192c8e0403b870a2ff4906888b0fee51d45e34013870a001439f80750746194ca8a93c08023004c1c780110c0100be19b82dc8023002c96c80110726004a008c03b005e006c008869102e6013c0298e168023004403f801a8023006c017801100ee387470c831d18e501de017813d00a7004c39c807700a500ee01d801a80ff4b7c009403b8022004c39c803b070204f203cc32f07721f8a008c01b002200bc58983b9065e004c39c8053033a108c5ba401180f200bc009873900a600440ce8085191a01fc71f40858026416439c819d01223b0437292df010a13241f385cd03a216340168455191e101c178409180261ce40298c9300fe3902042c0130e7202140e88802810b0014009873904fe0eac0428031017215fa042c0130e72014c6198cf500ff0cbc0f04011800a0044009873904fe0eac1ea807f105a0f94970848080ff003403f83b91926318c1a28c9080ff003403f80851926318c6488c8109721bc41e9408580261ce4029832f010a108c7204085865e014c00983390e72108c041d2df032901fe764801280230014009873904fe014c72d8c8d0022194c72e82971d9238fa008c00500261ce413f83ab07aa48bc00883e480f3004c00d873900f22e04368951e80f3004c00d873900a600bc5898b6700ef016c9e24053834e2aaa028c0e5070500be1c0801380ee00bc6f48013000e18bc0298079053601440498cac80f70bcc00f407980a601e467e807b00fd01e603f8053010a01e403d8082810b014c6f4802f06b2356a03fc0531bd200bc009800700ee01445c14079876a37a4373807728a6482c3ae82170899014e00280771bd200bc00980070c961c54373801b0d0e2e4c0298b3711e22c9c58082b10ffe2e12029c00500f201dc6f4802f0026001c38a864b00362e4c03f8bb1066e2f5c343862f0d221ffc60e929100a64aaa03fd3291bd101e66f4802f0026001c03b801b0e2a192c5c9873d186632e45e2803b80b6) (ReplayFast.packedGroup 6 0x241c9d891a90cb216342f98091185a527499381d105e6015c09e409180da01d404389072afe1b9c027824d0c5e0a6c1e49191015d021e2c5808700da01d442f806d00ea0564656888b111222543fb91b10ea216141ec801105e6013c126864f0dce0e1c81c91bb0b1a0db2043c06d003616c403a858b02b230bc376870d111622243f087eb0122002c5e1406d80da162c05680c9009e193c24f87150e12060c043806d195a222c3f08ce1026a33741d580b3065a0d041a383491782160c1a9812500220474537815b018d02ce01d871519c204d466e85eb0e0602a402783ab0c9e127c656888923621c2427d80c109f21d0c059907b016a100405c86590be603346dc828d025502e6027933905e636dc14340b5910e4dcc24d40b38bd602d438a870301523c24443921f054902b60368cad1116215c0648087030602cc2fb8501009e17e42c58889236222443af886705361b9c30281f919be33844a180ad196502ce2c585db19bd02be0058bc0810f013c05987150c9e021c057801a810f01b42c580c90166013c327849f00da32b444491b111221d7c44587f70fc2006c2c1801101aa34e41d581351a6a1c0c2f580b91ee2021c13e828d051e42a432c888708ea11cc4c880d717a209a49e1894c81af0d04a2d40b9842e4c745e883410466091405c40878b1a013c043828681ab013c65688950ea222248d89039293a4c9c254944c816701b4064804f0306162c0598cad1116215c7c5840d082e3ce437388892362219c491850503f20cfc06a8d391d420e5caaa40d5995a22543a88889236240e4a4e9327289a29d425080e503860b3c4da835a81670eac00580d680db03246568889236222443af888b10ce013c14d806d1b9e264c3738cd301aa37349d393d926da197475095550592513405940d581ce196406a40e780da03246e781351b96013c6698cad11161fdca93827d01ce208425540e7809e01b466983b501e6062a06ac04f00da03246e78cd3132632b444491b111221d7c14d944d236a42a434a9339059a02ce0e7831e80db013c1d580c9195a22248d888910ebe222c43387f70fc20a6c00580f10e061614008801b0e2e00941c5818b00da407410b80e7043603d44a380ad19de17ac06a808701de4c14059815a810f32b4448875f05e6021c34b40f5995a222c3f087f7009e006c012818b00da0eac1b840ef875600147b8828708ba03ba036c04f195a222c064801b004a062c2c28011001622543a88889236222443af8c0f178601b4993944d207252742548bfc81e3013c07880f3804a006a078c04f075632b444587f70fc2062c0788ced06e211f2078c00b195a222c064801b111246c43fb87e1026a039a077c28d2081039e816809b19e103261bc8cad1116032400885830316002c02783ab0fee1f842c28bf106e2334a064c04f0756194c064801a81af32b444587f70fc2337c5fe83711a6d028ea6e8010811f1214008404f8306023c02780a2811f4ca4073804f011e028a068c2f90761023e027808f203a086c6568889236222443af888b10ce1fdc3f0801b01362cb44718135165202b459580d1010e4ce2068c04f0036023c656888b0fc21fdc44491b1203a026c43388910ebe086c59688e3015a2cac09a8b290dce0344043872e81a3013c00d808f195a222c3f087f7111246c480e809b165a219c448875f0436238c0568b2b026a2ca4068808723690346027801b0b62023c656888b0fc21fdc44491b1203a026c59682f90602238c10d822311221d7c42b83bd0e5a1a541c4849310560a9c1bf846d01a20d4c35c83350bee0abc2448409098503460928b24815b1b9c9d393d926da3a84aaa8301039e124c1c8409bab3e0dc481c81d10e461a92047c6e7009e028c126862f1a52407410d870d13661d744458889112a03943f087f72362072c1a791a9236a070c25082cf011e2c244709584811f0f2401a8b2c809f026ca68809b01ae006c656888900160344027820d195a222406b809b0016034442b84cf001a02b42ee8f8b011d034658f8af7167a062c373823e8137083400d809b01a1035e06b801a809f0ed402740d78e2a192c5c9862f195a0834056809b01ae023ca678254811f1f84348808e81af2ccc2fa858b02a9034600580ad815a2f445e086e701a206944cd82190ffe4392068c3b5099e013a056c0d7041619b43488cad111622242c588572362095448583b520724c9ca26959f009e128417d82f50386133c14c800d0c925694a0d8676814732b444a8751001640b4042858b031609545c88afc810b2bec5e88b91178101f616781f2809f566c87d91a8806b0ee401a801108de1fe44518791073900d6376902506c20f5400383b90ff2202c451839d2a1e0f6c90d93b1032609f40e8858d0cb215bc00d86d7019a15ec3908729041d00963a08035004a08b403e8655009e0e3c04290cf00461e3c0db4085847a00d61d2838d03d60c5c3d7838f0e820de400583d5006a021420f823504820b4c06880ad032e028c0a081eb0e820f9a01ac55b0b1a0c5c3d783ad235207ac3a08379074a0e34005831701de0b1c05687af032e013c0bd838f0cbe03c401a93ad0aa503c61c78de881df156c1389059074a0e340f583170f5e05ec1c7804f0b1a1f6c3a081eb075a3cd41f381ef27a646a432f812f1cf6443487e816b2345)))) (q (q (ReplayFast.packedGroup 6 0x2d2030c12501b501760388075010a031c231808a8067162c021402b8cba3a849209410804b156c1c7800b006616341bc80250f5e0eb443c80d9032600ac02e931900c100ae06581dd0fbe4be401540cb81920d4a019c03304de0fa479587411c8a032c313411380aa00da088c023021f162c01a410d8b16021a04fc58b011500ee2c58070806700ec1ae8325071e027c02980b5021a0f7c01988a1258900ce19282f3004a1f8413486ef0e5e22943af8697006504361c7800b00ae0e3c059c00b01a900ee1c78317064a0bcc00580b5006e009401d80b3006e04340218415010d04362ec92fe807700dc800885710ea04348e59397007504369cb902c811b023478e402586f20e3408e81eb074a06d40128707294e0e3c05c858f0aa5042e43188a28213002c5ee400d889e0032080c451001903ee2a7800c81f3150c00640f78856003207ac55f0b5d004624c801081e711d400840f18b420042077c4fb002103a6279801081cf1c5c00840d9804a0d7a069c09501a5032e0658428817f009405f40c1a8a2030206bc05701ab162c04240cd84020ed435a810480970ee4025409380ea162c04940c986620cbc01540c7810a031610f808680fb067c008405380a6162c03e40c1a6ce02d2003c0070d6d017e003805e806f001c01b4065800e019205cc0070cbd02d6003812e8167001c20540b1800e0902057c007076502b600383c2813f001c73d409b800e3d0204cc007290d025e00389c08127001c6a54091800e3742045c00718dd021e0038b62810b001c600407f800e377203ec0071c0501d60038d3a80e3001c702406d800e26ea030c007179901760038bba80af001c6084053800e38ea027c00718fd010e0038b728077001c5d14035800e338a019c0071a3500ae0038c3e8047001c679401d800e38f2009c56f0021001e0098359000d004e009803300ee0184373801d0a9600cc721401d803a001c030803303160eac67590db195a222c44a825f0ea20fea00ec01b004a001a009c00706b20dfc00980610046007401989571269008e00383ab003607941c6816100c200cc011920d1116222444a87e10fd61d44861925104be0d3c61b80971979008e009801d8b16141c03080331c864284633401781ca0b3c0494013800e0d6401989d5071a350c009869121b61b9c003829b236a46a44d9875d0942070c0274013806638bc6a190db195a22248d880330dce0184750801d19d5001e00d801300560d740098061195a222c3f08017000e00ec009802b0046163403f4023806a32b444587e1002600ac3ba800700c246a48f286592936008c8ee821728a60d5c09284fb29d2067c432825908d900d6009802b0c5e001c030803500a649a42c1801100fe16348f88023008600cc59d801d1651014e01a8007195a222c3f0802b0dce004c0308023042e015c011821705da4f7201ac013006a004c1238013000e14dc656888b025a0184a29807106fe29fa01accad11161f84096800b0046085c045402b995a222c3f08007002601840158023042e162c199402b800e004c09680350056162c66f814f1f5d00d61b08007002604b42c5802b006a2c8c7d78cad11221d7c07c82fd273a4e9c32c93411a2500d66568889236222443af86e7163e24fc6608cc3274e4f64750936d05ee0bfc094402b995a222c3f08013022e0182003c02b075a46a42c680070ab6062a015c0070316004c01182730f5d001e009812d00560f54003801324d2229ca268cf1236a0ef41dd91e5195a22443af87471116219c1ea800706c21b9c9ce8ee50d2a23ac5b68b6f01d2177c958846b0c6900ae009812d0026008c10b80610dce514c59282ed19e1004e00d8cad111246c444587f70fc200ac01980131a860184005809b04c5004e1bc801b006600ac675806118ee0f04009920d11160e940f5825e8027004c019801b071a3d844408da101f500ae0368061006600ac029805d0aa211b45328035151d014e036802b000e18bc009801b00c200cca248053186e328400e8c4c80a7006c036801303ca00cc01590c300c232b48958889023a1fac04c8f7e805701b400d80750f5e21e41c6803300c200ac6d08f6100a63ac203ac01b00da004c019832306220d7c04f92d680db0de403680750066336a03ac061003632b444587e1111246c43fb809a80db00cc69940618036002c03a835900fa2bf4036902d00c22ff432e93a7236a0bcc17e83ad0f5e062a030c00b00da40b403a835900fa2bf4326835d00c20bf4148847d219e085c144407d8076006c03a800b00da40b403e858d23e24f645fe80850cb2526c5058435010e49a4872408780ea1dd4a4d802323ba4e54121835d06b21c2477d80c525060e540f295ae810b01d400d806d07fa01f6005902d00fe2ff403e80b10aa2156c2798207140e001a03fc24301b208c4011407da41a22543a8888923621b9c1ac800b274e3a8417983ad0f5e162c0424075801600cc2b1406d8066006c096807e80af4a2c98e8b08809f039403e4033810e01b4027824d00361c5405d862f00ea0a6c01986e718da26d469c870d0772222c4448895236a46a43fb87eb0ea212846709573215652748d59327037a07f2019c08700da01d402b8c43009e09343278cb3293e00cc69a4057995a22543a888890fd646c444587f7010e01b4027824d00ea) (q (ReplayFast.packedGroup 6 0x3cc05183b9065e19cc33a86ef003247a4a508611027204242c68045101221fc270852a808b0f6c02283d881fb0cbc33486730cc619d4377865901fa0412084c02d008a3f6a07ec173077200d40608a4511ee03f2082c3b9006a04140848fd3149623fc07e4109806a0ee450c80fd15c5041601a83b915da28a407ec0191e6103ce0798e4f16fa3f4c72340f382e603045bc40ed81320ee49db832f0cd2198c32c80ed07b220243f0835301fa03cc09280c116c903f601a8ad1024a3842076c0990dde19d4331867307724edc07e80690032528412885d9065e19a402283db005a20240e687e10fee21fc1a9810301da33e4a52814a81db19cc04c86ef07724edc33a866301fa01a400c94a1008a00b419783db10121f841a985d910fe01e432c80ed018216245aa4045837e011200cc7630efe22a4405873307b600641ec40fd8bb20cbc1dc86ef01160da421081c30fe21dfc3a3880b0c360f64035804481e705cc0108099006a002c0608207159e2b2c51f864b043e1aa417992e281e30cbc45088a311521f843bf875106a643d4a5040efa27e422c89883b722bd03b6250851b039a040c42b822304361584800859f07e60abc42640e984a60b3c43540e18bb2038410d822301ca03a410f832f0de603b4034806b0d461fc43a3861a81db039407081c3065e07cc0be80630c8216dc45088a303b61f843bf83dc81d3070c19786f30942165490e88a111461f8443f877f23f652840b180ed0f5a5572070c5d907720cbc37993bf050a108478e8213005a086c10f8223114201a412981bf01ca1f848fd88fd01da1eb43ec829f03b60c1c25a8fec802f01e49df87c523fe4b8c0e18067002d036e63c8125176903660549444815b02a42e840a1814202b406bc0a90035005600a8108819f00548b84007819e001a06ac9c3000d034600a947e819700545ec40c98c46001a063c8ab000d03160ce80068183236c00340bb8ae6001a05cc01510bd02de8c18006816b3b0400340b3802a508a058d2df000d02be9078006815b47d400340a98e72001a052c6ff000d028e37e800681431bec003409f802a35ba04dc0151885026600a8b8e812f00540c54093802a25ca048c01517a1023e00a8d34810f00546b84085802a3592041c01507a101fe00a8a8480f700545474075802a2a32039c01517b901c600a8be080db00546bd4065802a2c2a02fc015174d017600a8c4c80af00546294053802a2ce2027c015146d011e00a8b3e80870054661403b800e3b240414037800e0e047648c70806b0e4c0034033802a563ca2540319d92001a017c0150799009626894e080470e04003401f8dde1bc40ca401d834a56fa003c007002b009400d401189c61bc430240078016007401180330222007c0088053000a1d0c327849f01ae0eac0118093000e00542c28031016a0dfc1da80d7006a2024450802e806b193c1d587f704be20840f4827d0862549a017c5eb076a193c38a9327293a0bcc0e8802f06ee03c407480a5011e03cc05b40238022014c38a8093003a007c00380150122021401a8097010e0ed41d5864f000a1d0c2c1802303a2097c40488a1264e514417980b50e0617ac017837f01e203a41bb808f0152029407989ae805f02b4a4486f11ead008e1da80368023024c00e80070022008c0428035010e160c1da83ab003600bc01bd2fd130e064c08e81252b7202e2017c3b503a2097c45094511d4202d437880a300fd008e2c58011802200dc003865d01de0242008c093003a001c008805700460244021809906620eac32a80e105e6098407e4011800e18bc049801d0b16021401a8097010e01d42c186d50326195406d80d92406004200ec093000e0bf40658111076a0cc475a8105042e087c029900b006d001e00f8006802b032c00f80c90222026c00a801d0316013c379801b0b6200bc1d5807300760bcc180804704fa0174029805f054607442bf4047a8d6515c3fc87f7008e1dfc40494a10f56527202ec64f057e0194488403ba53e2f240ab933500a609f40af80b4805f010c231802f05fa207c0384015803e00ec00f80cb0222005404f80c7069a1bcc2c5808700ba00bc7938201006e014c13e864d00c90056063809b003e044406580c90076027c1d5801b0b0e162c0368073023a049409080b903ca56e412f81930fda2024450804b002a0224a5080d1050a0c0433282da80e71bcc1d5829b04d2261c3ef81d123621fac51082a328a24642038c037042e055c029864d00e1007e00d8073003e0284021401f80e6002c02b812d006e007c10f91c9004501ce00580d50126007c03987e50fbe1c4c8d88a21021e04b401b858b0b06039c05d8087043e0ea42fd80530c960e1a039c10f025a00dc98e821f0b06039c05d810c803f024c005801f00ae0284021807b00e602c2050c0910036161407380ba80f7008c14d8173006e087ca2b8eb5003601ec057401f8166007c00d80bb0b06039a00fc0c1021a05cc01b801b082a015405080b9024a4a1c3f28749003e0bcc75a8034803f007c95e80530cb23ec401a40c1880e085c9b88037082a0312050c407025a0284089407580ea1d3c45480c081df176c0778695239e21d4243943a81df122429440db8caa1b5c0778da3173d036600893850025032e00580d6818f162c03a408b865e1bccab34071a19e) (ReplayFast.packedGroup 6 0xd84013811d02c2014c0b0805706c2004c040827104ee02d436586cf004a02c40548027023a17442ea848f07ce029c11380d3012a03d4202802f00fa00e410a828b05d20b7c0328c268027005400d803102c2015c1b0815d0286011c1b08012802b006c0188047002a058402b8361004e047460b805d02ba05842a9827904ee09c4026802f01dd017604c836102c20c7457f83ab046a014e0ae8552808f03ec07c8c02802b015c00d80310142017402380010526005405b8052808f02840e8804727d60052023c16106c205740e880472b560262023c143008d01766138c17000203dc0a1810b1e01015e02b80231759015e01192b8804f009c011800b00ae006c018800b0046009c0338bfd00664ef402e8c0f18063a84451877f29962f0a02ec01b0062002c011802700ba019c5fe80330016008c9de858b17e6160c073858b0a72138c0a188430b3616745ff8091120a031c750929f17f2228c18082f900563de44314067803602dc02ec0270322002c013805d00362bf404b80b500ca029418e8bac80cb02d405880a500e6014c5da405d804e006c01880b5014a019429c803b013201745d74065816a029401890c5106643dc02d858b1756050c01d805d863a2bfa02dc00b0046017c0a1809880af4ae45d6405380a60bf4061405382ae4392024c64d0bca035402494b080a3025c2c58090808f03dc87640278046011c01380970b16026a023c01b0046015c0298047004e016c028858b161d016e2c58c2c80af02dc0298047004e015c29c858b004631ac32e80b10d0a468a02bc047007a009c01188bc80a7011c013802326c5011e01e80270046011a028cf531721011e63e8c710de202e4617842704d209f43ef87e1236220243988ea121822e4432c8c7b18f2549c5884027804e025c02387df2789011e3798027012e0cbc3f5883d008e006c01880990022050c798809d09c653b429083c7078a07fc291879b0b36184c0bb817901be09b2023c027012e14e40214045a3f61f8440487df0fd646c4a50811b050a48741dc813f09420b641ec805107b5009e00d80a900b647ea00cc4cf20e21162000c0010cd2008c62d86590032011401180010cc6546200cc047003200040118663004e08ec3348cab0cb24e54805827d042e515c61e40478002008c33180270cd232ac6508047163602dc9eb4047800217640118663004e08ec01a8a6925fe049463e40278016008c33486590042011c0138bfc808f19640608173004600d40008669008e299c64f8ed916324bfc0928c7a808f008c32c8021004f192c02340198002198c30786590046002c059805f00ae192c010817301821aa402e806504e609bc10f91250c2a44ca000c00b0032000433486630cb22ff4038864b00a6009c06540538032000433180710cd22ff4325802106c21964023c0bb0d520c4c13780531fbd006601e8001001600d410380190772198c0238c170036050c07c80f7011a218c2c6880b07b6074405640478002002c3348bfd07720d8432c80210c961aa4137934b04b90066000866900162ff43318659006a00f400c80458c96009c00d4019981e0d841038c1702860ee429c815d002700bc87140098a06140415d83528003000400480470bb20cbc37781850c1a1f7c8fd850b012d00260098069001200042ec832f0ce6198c33a86ef07720064a508109008a202443f851b007a03b2009c001065e19d400983b923d2022c3f6877f0fc2202c94580e107b1004e00085d9065e1bbc00983690fda21fc023c09709c6010a009c0010012176419786630dde19640678097015e0264271887f0fda02740608035009d00269db800186c219a4331865900020024043809f0042192c354831304de011c30a80130176465c029c72d01060972023c0090002196433180870cd2027c010864b0d5209bc18986a70126011c39683cf2295011e1b08083227d010e04c803d8062006a009c0870c96009c232808480130004331866902e601b432c939504fa00243ef8a212a1e010a004c1a12515000633486630c1e002401a8013065e1f7c19487eb000247a2009c1732516085c8058aed278a229a000c6ef0cea19cc00080690c22094400994a10772202c45183db07b20a1417d81c3065e16dc01e91fb0fbe181428d8561070500f60b183a680270ee419787ed0ec61dfc3f0887f1152202c94591fb02060a141ed83d9043a070c17d82e706b6191427584ef0b6e167a004c3b900020cbc33486630cb2004c8f4877f0012202c6878d0d07b20084325949880270ee419786730cea1bbc30880130ff21fdc194877f101252841ed88fd0079004e37786750ce600040348611008e00d4029846d2a1e004c14e8fda80a71bbc33a8673000201a4308804707720cbc33486630cb203c414280131a1e343402980210c96526407140138b1a0ee4197931b12f6064c404887f294a138400940539a1e02bc67b4047865e0d4403c87c5277e4b8c3ef81c305f6288430281070a360acc0eb83830ada139498d8cea807b0ee419787f90e9e1fdc1948785115220248fd8103050a0f6c01e83d880131fb43bf87e10fee202c15440018cd2198c32c80010012021c0608052801305cc0368fd3008d000619786630cea1bbc1dc80a300ce000400480ab0d461f143bf822910161dac82783d881471964331866901fa))) (q (ReplayFast.packedGroup 5 0xcbc006802b157e01ec0688acb0a66078c56b8807216500ae00b8038804b0054015802501f6006c07c80311c1500ae001801d065e0054011803500f6034400091ff266a4874435821705e62284454824f0fc21d4413d91fb07b6013408e81d10366064c044846c804b00740018025004f005c04b40258006007401280170085009637b832f09c6050c07b94ed04ad00760118015253600340118003003a1bbc0008025003602fc01b8b1101ee0c2a012c023012e006c67f81d10afe30ba00ec023006a000c012821f003a105404d86ef000247846164025801a0094011801b0b1641645874025801a008c01a800300aa00742c5858300262c3a00ec0610c8d00269e2883b00aa00242864017800200a2001c01b001a05cc001801d083e00d41038031008e008c019802f22d9000e00d800d015e00d4103802300a200942679059003211ec91582ef0d3a56f422c800303a209dc2c780331e062bcc57a83a115fd00560b9800c8027039c064400d806a004c00d85b1002a003400582070056008c0138217002e28cc17e8eb508d9009e011800d004e0054009802b201600ec47a93f9077d00ee0378ac28057009c00d951f0da2031a00ac00d0029009e009800d0016081c0118015003600c403b85b1004e2a9c52d8aa911720cbc1dc86f309c6012c40f887f1476176c05b8ab2804f16c42c58a5d117e2ae419783b90de6005c025881f04461f844338a3d23f602dc5618283284a08dc015955508c203fc2604015812e162c03f4013a096003600580230026009c0928015001a31f40138013024a025c078921d0002028471a400d802a004c0138125012e047c091803b003600c401e81d102c605bc0e9817103aa012419780f1273e487437994a124121f141e4866709421dfc411880b07b20bf4349800d0202014c035851907de03ac30440498062025c63886f1185e0124750865d019a22840a38b10809300c463880a9012e31ec05b8b1105fa3f5475a858d043e01242e9403d804e004c0928097002a006c01883db2b56202c3bf80a10079012663d804918ed014e70780b716c900f6092809701b6539c0ca403b803600540098027024a025c05480310162009401d832f01e2018c0f081948077025c0b0892d01b60004ad5815d03a2058c0b880ad21c620c487c40158026009c09280b88027004c00a8023174a017a00ac01306c200ca009c02700ae004c0e8803d003602d43728015007200ec32c87cc8077059c0b0836102ba141c0508c0b000200bc8744039812e14e404c401580ae0d84017801b02c2004c02b8361007a05740e890e30286016c60b95ab0075004e01e801b00ae) (q (ReplayFast.packedGroup 4 0x207c0028b6c8013008c01a8003000e00040078a1715be002464e400f800239cc20f80070772015401a8001005e45b407d8ab08013049400785830011001606b8004801302f402240078036025c00080b10b16023a000c0250002176400e800d006a000c0048119004e001a004c025000200740018009004a0004001801d00aa01640068035000f001c00d4009824a03ec1978008800300740068021000603140008099002e00ca000c02b004a1764001801d065e003401a80010a72138c2998011006e1f7c03a928d20b2013a000c00d004a007401a8003012e17640008017002500ae01285d9003a003401a8003005600cc01c80970002004e8ff8037043e13a40098a3c8073003401985d9065e00d401c801b002241643ef928d009d00e601984e30bb200de00093d127f500ce01080c5006a0d0a015c00d0042031400e8003005600dc01c402b8006009c00e4025803a00340108015004600d40018025018a00ac0198039006e009a01cc017013100de09286f7065e138c0a194ed0f361fb441f817902ee3cc404e85210a46037c21682b515ce564c01f804101ba0d52019c6f7065e2afc03d88cb01a22b2c0009335243a21ac07484e31142228c454825127a21f843bf87810ea2178430991fb028a0f6c28f8127024203942cd835a8057) (ReplayFast.packedGroup 2 0x2c00380a10002000c00d800d015e133c011801f01b211ec00c95bd0cb207442bf802d1871000600580008007002c00a80a10002002400180351581000e00480011c56001c001802318f200a432c800501822db410f87c50036050c0188194800b001c0008c79077238ac0018e35114e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38719 : (runProg 6 (evenMask 217) (s38719,get4 s38719 0) p38719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,Z6708,(R u1 Z3 1)⟩,⟨(R u1 Z827 1),Z4611,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1703 65),(R Z5371 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z5747 u102 102),Z2596,Z2596⟩⟩,⟨⟨(R u84 Z183 84),Z3837,(R (R Z6980 u52 52) u116 116),(R u84 Z183 84)⟩,⟨Z1032,(R Z4824 u93 93),Z1032,Z1032⟩,⟨Z1925,Z5473,Z1925,Z1925⟩,⟨Z2863,Z5956,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4248,(R Z7336 u99 99),(R u1 Z392 1)⟩,⟨Z1202,Z5200,Z1202,Z1202⟩,⟨(R u46 Z2141 46),(R Z5562 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3058 121),Z6176,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4474 u106 106),(R (R Z7796 u52 52) u116 116),(R u92 Z575 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5285,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5653 u102 102) u106 106),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,Z6448,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3656,(R Z6772 u99 99),(R u65 Z22 65)⟩,⟨Z883,Z4695,Z883,Z883⟩,⟨(R (R Z1760 u102 102) u106 106),Z5398,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2657,(R Z5768 u106 106),Z2657,Z2657⟩⟩,⟨⟨(R Z272 u14 14),Z3882,Z7044,(R Z272 u14 14)⟩,⟨Z1082,Z4845,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z5496,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2914,(R Z6004 u99 99),Z2914,Z2914⟩⟩,⟨⟨Z450,Z4322,(R Z7485 u108 108),Z450⟩,⟨Z1224,(R Z5223 u93 93),Z1224,Z1224⟩,⟨Z2212,Z5589,Z2212,Z2212⟩,⟨(R u126 Z3201 126),Z6240,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4524 u102 102),(R (R (R Z7849 u52 52) u108 108) u116 116),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5308,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R Z5670 u106 106),Z2428,Z2428⟩,⟨Z3443,Z6516,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z6859 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z4776,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨Z2766,Z5793,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z318 71),(R Z4010 u106 106),(R (R (R Z7156 u52 52) u99 99) u116 116),(R u71 Z318 71)⟩,⟨Z1126,(R Z4863 u106 106),Z1126,Z1126⟩,⟨Z2048,(R Z5517 u93 93),Z2048,Z2048⟩,⟨(R u121 Z2950 121),Z6052,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z500,(R Z4374 u93 93),(R Z7615 u99 99),Z500⟩,⟨(R u121 Z1265 121),Z5245,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2250,(R Z5610 u106 106),Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z6304,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4548 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1566 63),(R (R Z5329 u93 93) u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u46 Z2467 46),Z5705,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3505,Z6600,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3786,Z6919,Z87⟩,⟨(R u84 Z948 84),Z4805,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1877,(R Z5455 u102 102),Z1877,Z1877⟩,⟨Z2829,Z5829,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z340 7),Z4193,(R Z7258 u99 99),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z4890,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R (R Z5539 u93 93) u102 102),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6110,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4422,(R (R Z7714 u99 99) u108 108),Z546⟩,⟨Z1341,(R Z5265 u102 102),Z1341,Z1341⟩,⟨(R u46 Z2296 46),Z5629,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3337,Z6368,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z795 78),(R Z4575 u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u92 Z1633 92),Z5349,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u57 Z2521 57),(R Z5726 u102 102),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,(R Z6660 u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,Z6739,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z4637,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1715,(R Z5376 u106 106),Z1715,Z1715⟩,⟨(R Z2610 u116 116),(R Z5754 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z194,Z3858,Z7003,Z194⟩,⟨Z1049,Z4829,Z1049,Z1049⟩,⟨(R u46 Z1935 46),Z5479,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2874,Z5968,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z404 1),(R Z4271 u102 102),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u1 Z404 1)⟩,⟨Z1206,(R Z5208 u93 93),Z1206,Z1206⟩,⟨Z2151,(R Z5569 u93 93),Z2151,Z2151⟩,⟨Z3071,Z6192,Z3071,Z3071⟩⟩,⟨⟨Z583,Z4490,(R Z7808 u108 108),Z583⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5289,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5657 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3412,Z6464,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,Z6790,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4709,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5418 u93 93),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5772 u106 106),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3886,Z7052,(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4850 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z5501,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2926 u116 116),(R Z6014 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4330 u106 106),(R (R Z7510 u52 52) u116 116),(R Z461 u14 14)⟩,⟨Z1228,(R Z5230 u93 93),Z1228,Z1228⟩,⟨(R (R Z2237 u99 99) u108 108),Z5596,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u126 Z3208 126),Z6260,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4530 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5315,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5676,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3469,(R (R Z6528 u52 52) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R Z6866 u99 99),(R u1 Z44 1)⟩,⟨Z909,Z4780,Z909,Z909⟩,⟨Z1833,Z5435,Z1833,Z1833⟩,⟨Z2771,Z5805,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z325 71),Z4022,Z7176,(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z4869,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2061,(R (R Z5522 u93 93) u106 106),Z2061,Z2061⟩,⟨(R u121 Z2954 121),Z6060,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z515,(R (R Z4383 u93 93) u106 106),(R Z7629 u108 108),Z515⟩,⟨(R u121 Z1277 121),Z5250,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z5614 u106 106),Z2254,Z2254⟩,⟨Z3319,Z6328,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),(R Z4556 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R Z5336 u93 93),Z1574,Z1574⟩,⟨Z2490,(R (R Z5711 u102 102) u106 106),Z2490,Z2490⟩,⟨Z3521,(R Z6616 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z6926,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z4810,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,(R Z5459 u102 102),Z1893,Z1893⟩,⟨(R u63 Z2836 63),Z5843,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4206,Z7264,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z4895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R (R Z5544 u93 93) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z6124,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4431 u106 106),(R (R (R Z7728 u52 52) u108 108) u116 116),Z551⟩,⟨(R Z1363 u28 28),(R Z5270 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2302 46),Z5635,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3352,(R (R Z6396 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z799 78),(R Z4579 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u92 Z1649 92),Z5356,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 Z2542 121),(R Z5730 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z6672,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R (R Z6746 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),Z4665,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R Z5380 u106 106),Z1724,Z1724⟩,⟨Z2626,(R Z5758 u106 106),Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R Z7019 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z4833,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1984 7),Z5484,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2878,Z5980,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4278,(R Z7440 u108 108),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),(R Z5212 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2190,(R Z5575 u93 93),Z2190,Z2190⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6216,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),Z4506,(R (R Z7823 u99 99) u108 108),(R Z594 u108 108)⟩,⟨(R u92 Z1439 92),Z5296,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u63 Z2404 63),(R Z5661 u102 102),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3422,(R Z6480 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,Z6823,(R u65 Z30 65)⟩,⟨(R u84 Z894 84),Z4724,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,(R Z5422 u93 93),Z1788,Z1788⟩,⟨Z2735,(R Z5777 u106 106),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z306 7),Z3990,Z7112,(R u7 Z306 7)⟩,⟨Z1108,(R Z4854 u102 102),Z1108,Z1108⟩,⟨Z2030,(R Z5509 u93 93),Z2030,Z2030⟩,⟨(R Z2930 u116 116),(R (R Z6024 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u78 Z477 78),Z4341,(R (R Z7537 u52 52) u116 116),(R u78 Z477 78)⟩,⟨(R u57 Z1242 57),Z5235,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u99 99),(R Z5601 u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6276,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4539 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1555,Z5319,Z1555,Z1555⟩,⟨Z2454,Z5688,Z2454,Z2454⟩,⟨Z3489,(R Z6576 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z6878 u108 108),(R u65 Z64 65)⟩,⟨Z932,(R Z4788 u102 102),Z932,Z932⟩,⟨(R Z1844 u52 52),Z5439,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 Z2809 126),Z5812,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4033,(R (R Z7200 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z4873,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R Z5530 u93 93),Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6084,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,(R Z4393 u93 93),(R Z7656 u108 108),Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5256,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2258,Z5620,Z2258,Z2258⟩,⟨Z3323,(R (R Z6342 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4563 u106 106),Z758,Z758⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5341 u102 102),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z5715 u102 102) u106 106),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3530,(R Z6636 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z6950,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4816 u93 93) u106 106),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1909,(R Z5464 u106 106),Z1909,Z1909⟩,⟨(R u63 Z2840 63),Z5854,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4221,(R Z7279 u108 108),(R u71 Z364 71)⟩,⟨Z1177,Z4901,Z1177,Z1177⟩,⟨Z2105,(R (R Z5548 u93 93) u106 106),Z2105,Z2105⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6148,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z559,Z4436,(R (R Z7778 u99 99) u108 108),Z559⟩,⟨(R u92 Z1373 92),(R Z5274 u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2332,Z5640,Z2332,Z2332⟩,⟨Z3359,Z6416,Z3359,Z3359⟩⟩,⟨⟨(R Z809 u79 79),Z4590,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5363 u102 102) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z5735 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3577,(R (R Z6684 u52 52) u116 116),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z6757 u99 99),(R u1 Z18 1)⟩,⟨Z871,Z4681,Z871,Z871⟩,⟨Z1734,Z5390,Z1734,Z1734⟩,⟨(R Z2635 u52 52),(R Z5763 u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,Z7026,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R Z4838 u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1992 7),Z5491,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5996,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4308,(R Z7475 u108 108),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5218,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2200,(R Z5582 u93 93),Z2200,Z2200⟩,⟨(R u126 Z3195 126),(R (R Z6226 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4516 u102 102) u106 106),(R (R (R Z7832 u52 52) u99 99) u116 116),(R Z621 u14 14)⟩,⟨Z1461,Z5303,Z1461,Z1461⟩,⟨(R u63 Z2415 63),(R Z5666 u106 106),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3428,Z6492,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,Z6853,(R u65 Z34 65)⟩,⟨(R u84 Z901 84),Z4772,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R Z5426 u93 93),Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5783 u106 106),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4005 u102 102),(R Z7141 u108 108),(R u7 Z314 7)⟩,⟨Z1121,(R Z4859 u106 106),Z1121,Z1121⟩,⟨Z2042,(R Z5513 u93 93),Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z6040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4357,(R (R Z7576 u52 52) u116 116),Z493⟩,⟨(R u57 Z1250 57),Z5241,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2246,(R Z5605 u102 102),Z2246,Z2246⟩,⟨(R u126 Z3302 126),(R (R Z6288 u52 52) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4543 u102 102),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u63 Z1560 63),Z5324,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2459,Z5696,Z2459,Z2459⟩,⟨Z3498,Z6592,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,Z6904,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4801,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R Z5444 u106 106),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2825,Z5823,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4041,(R Z7234 u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4884,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u102 102),(R (R Z5535 u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2962 121),(R (R Z6096 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4407 u93 93),(R Z7674 u108 108),(R Z541 u79 79)⟩,⟨(R u92 Z1316 92),(R Z5261 u102 102),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2262,Z5625,Z2262,Z2262⟩,⟨Z3327,Z6354,Z3327,Z3327⟩⟩,⟨⟨(R Z779 u14 14),(R Z4567 u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5345,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5721 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3547,(R (R (R Z6646 u52 52) u99 99) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,Z6973,(R Z164 u20 20)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z4820 u93 93),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1920 u102 102),(R Z5468 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2852,Z5863,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z369 71),Z4232,(R Z7289 u108 108),(R u71 Z369 71)⟩,⟨Z1191,Z5196,Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z5556 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R (R Z6164 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4469 u102 102),(R (R Z7789 u52 52) u116 116),(R Z570 u28 28)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5279,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2342 u110 110),Z5645,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R Z6436 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z819 1),Z4599,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1677 1),(R Z5367 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5741 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3593,(R (R (R Z6696 u52 52) u108 108) u116 116),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3611,(R (R Z6710 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z4614,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1704 65),(R Z5373 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z5748 u102 102),Z2605,Z2605⟩⟩,⟨⟨(R u84 Z186 84),Z3839,Z6983,(R u84 Z186 84)⟩,⟨Z1041,Z4826,Z1041,Z1041⟩,⟨(R u46 Z1926 46),Z5475,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2864,Z5960,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z396 1),Z4266,Z7337,(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),Z5202,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2143 46),(R Z5563 u93 93),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z3059 121),Z6180,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,(R Z4475 u106 106),(R Z7798 u99 99),Z577⟩,⟨(R u92 Z1430 92),Z5286,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5654 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,Z6450,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3660,Z6784,(R u65 Z23 65)⟩,⟨Z884,Z4697,Z884,Z884⟩,⟨(R Z1761 u102 102),Z5401,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5769 u106 106),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3883,Z7047,(R u78 Z287 78)⟩,⟨Z1088,Z4846,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z5497,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2920,Z6008,Z2920,Z2920⟩⟩,⟨⟨Z454,(R Z4326 u102 102),(R (R Z7488 u52 52) u116 116),Z454⟩,⟨(R u84 Z1225 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2213,Z5590,Z2213,Z2213⟩,⟨(R u126 Z3203 126),Z6244,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4525 u102 102),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u78 Z679 78)⟩,⟨(R u126 Z1541 126),Z5310,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2429,Z5672,Z2429,Z2429⟩,⟨Z3445,(R Z6520 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R (R Z6861 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),Z4777,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,(R Z5432 u102 102),Z1827,Z1827⟩,⟨Z2767,Z5796,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z319 71),(R Z4011 u106 106),(R Z7159 u108 108),(R u71 Z319 71)⟩,⟨Z1127,(R Z4864 u106 106),Z1127,Z1127⟩,⟨Z2052,(R Z5518 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z6054,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,(R (R Z4377 u93 93) u102 102),(R (R (R Z7616 u52 52) u99 99) u116 116),Z503⟩,⟨(R u121 Z1270 121),(R Z5247 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2251,(R Z5611 u106 106),Z2251,Z2251⟩,⟨(R Z3315 u127 127),Z6308,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4553 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1568 63),(R (R Z5330 u93 93) u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u46 Z2469 46),(R (R Z5708 u102 102) u106 106),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3506,(R Z6602 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z6920,Z88⟩,⟨(R u84 Z950 84),Z4806,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1879,(R Z5456 u102 102),Z1879,Z1879⟩,⟨(R u63 Z2830 63),Z5832,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4197 u93 93),(R Z7261 u108 108),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z4891,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5540 u93 93) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6112,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z547,(R Z4426 u102 102),(R (R (R Z7716 u52 52) u99 99) u116 116),Z547⟩,⟨Z1355,(R Z5266 u102 102),Z1355,Z1355⟩,⟨(R u46 Z2297 46),Z5630,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3339,Z6380,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z796 78),(R Z4576 u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u92 Z1637 92),(R Z5352 u102 102),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2535 121),(R Z5727 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z6664,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3616,Z6740,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z4640,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5377 u106 106),Z1718,Z1718⟩,⟨Z2611,(R Z5755 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R (R Z7007 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,Z4830,Z1050,Z1050⟩,⟨(R u46 Z1939 46),Z5481,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2875 u127 127),Z5970,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4273 u106 106),(R Z7419 u108 108),(R u1 Z405 1)⟩,⟨(R Z1207 u20 20),Z5209,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2154 46),(R Z5570 u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6200,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),Z4494,(R (R Z7810 u52 52) u116 116),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5292,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5658 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3413,(R Z6468 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R (R Z6791 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z889,Z4711,Z889,Z889⟩,⟨Z1773,(R Z5419 u93 93),Z1773,Z1773⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5774 u106 106),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3939,(R Z7064 u108 108),(R u7 Z303 7)⟩,⟨Z1103,(R Z4851 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5503,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2927 u116 116),(R Z6016 u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4331 u106 106),Z7513,(R Z462 u14 14)⟩,⟨Z1232,(R Z5231 u93 93),Z1232,Z1232⟩,⟨(R Z2238 u108 108),(R (R Z5598 u102 102) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6264,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4531 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5316 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5677,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3470,Z6530,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R (R (R Z6867 u52 52) u99 99) u116 116),(R u1 Z45 1)⟩,⟨Z910,Z4781,Z910,Z910⟩,⟨Z1836,Z5436,Z1836,Z1836⟩,⟨(R u126 Z2800 126),Z5807,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4025,Z7193,(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z4870,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2062,(R Z5524 u93 93),Z2062,Z2062⟩,⟨(R u121 Z2955 121),Z6068,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,(R Z4387 u93 93),(R (R Z7630 u52 52) u116 116),Z517⟩,⟨(R Z1282 u93 93),Z5251,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2255,(R Z5615 u106 106),Z2255,Z2255⟩,⟨Z3320,Z6332,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z722 7),(R Z4560 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5337 u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2500,(R (R Z5712 u102 102) u106 106),Z2500,Z2500⟩,⟨Z3522,(R (R Z6622 u52 52) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R Z6928 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4811,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1895,(R Z5460 u102 102),Z1895,Z1895⟩,⟨Z2837,Z5844,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),(R Z4213 u106 106),(R Z7268 u108 108),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z4896,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2097 57),(R (R Z5545 u93 93) u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),Z6128,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z553,(R Z4432 u106 106),(R Z7729 u108 108),Z553⟩,⟨(R Z1364 u28 28),(R Z5271 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2304 46),Z5636,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3353,Z6400,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z800 78),(R Z4581 u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1656,Z5357,Z1656,Z1656⟩,⟨(R u121 Z2544 121),(R Z5732 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,(R Z6676 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z6753,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z4666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5383,Z1726,Z1726⟩,⟨Z2629,(R Z5759 u106 106),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,Z7022,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z4834,Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z5485,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2888,Z5984,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4289,(R Z7457 u108 108),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z5214,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2194,(R Z5577 u93 93),Z2194,Z2194⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6218 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z599,(R (R Z4513 u102 102) u106 106),(R (R (R Z7825 u52 52) u99 99) u116 116),Z599⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5299,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u63 Z2407 63),(R Z5663 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3424,Z6484,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,Z6830,(R u65 Z31 65)⟩,⟨Z895,Z4769,Z895,Z895⟩,⟨Z1790,(R Z5423 u93 93),Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5779 u106 106),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3995 u93 93),(R Z7114 u108 108),(R u7 Z308 7)⟩,⟨Z1109,(R Z4855 u102 102),Z1109,Z1109⟩,⟨Z2036,(R (R Z5510 u93 93) u102 102),Z2036,Z2036⟩,⟨(R u57 Z2939 57),Z6028,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4345,(R (R (R Z7550 u52 52) u99 99) u116 116),(R u78 Z478 78)⟩,⟨(R u57 Z1244 57),(R Z5236 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,(R Z5602 u102 102),Z2243,Z2243⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6280 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4540 u102 102),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1556,Z5321,Z1556,Z1556⟩,⟨(R u46 Z2455 46),Z5689,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3491,Z6580,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R (R (R Z6879 u52 52) u108 108) u116 116),(R u65 Z65 65)⟩,⟨Z935,(R Z4789 u106 106),Z935,Z935⟩,⟨Z1857,Z5440,Z1857,Z1857⟩,⟨(R u126 Z2813 126),Z5814,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4035,(R Z7223 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1143 7),Z4874,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2075,(R (R (R Z5532 u93 93) u102 102) u106 106),Z2075,Z2075⟩,⟨(R u121 Z2959 121),(R Z6088 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z529,(R Z4395 u93 93),(R (R Z7658 u52 52) u116 116),Z529⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5258 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2259,Z5621,Z2259,Z2259⟩,⟨Z3324,(R (R Z6344 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z764,(R Z4564 u106 106),Z764,Z764⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5342 u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2504 u110 110),(R Z5718 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3531,(R (R Z6638 u99 99) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z141,Z3826,(R (R Z6957 u52 52) u116 116),Z141⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4817 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1911,(R Z5465 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2842 63),Z5857,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4225,(R (R Z7285 u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1182,Z5193,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z5549 u93 93) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6152,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z561,Z4448,(R Z7779 u99 99),Z561⟩,⟨Z1384,(R Z5275 u106 106),Z1384,Z1384⟩,⟨Z2334,Z5641,Z2334,Z2334⟩,⟨Z3372,(R Z6424 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z811,Z4594,Z811,Z811⟩,⟨(R u1 Z1668 1),(R Z5364 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),(R Z5736 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,Z6688,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z6760 u108 108),(R u65 Z19 65)⟩,⟨Z873,Z4683,Z873,Z873⟩,⟨Z1741,Z5391,Z1741,Z1741⟩,⟨(R Z2637 u52 52),(R Z5764 u106 106),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z268 u14 14),Z3875,(R (R (R Z7032 u52 52) u108 108) u116 116),(R Z268 u14 14)⟩,⟨Z1076,(R Z4839 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z5998,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4314 u93 93),(R Z7479 u108 108),Z436⟩,⟨(R u84 Z1221 84),Z5219,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2202,(R Z5584 u93 93),Z2202,Z2202⟩,⟨(R u126 Z3197 126),(R (R Z6228 u52 52) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4518 u102 102),(R (R (R Z7838 u52 52) u108 108) u116 116),(R Z623 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5304,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u63 Z2418 63),(R Z5667 u106 106),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3433,Z6500,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R (R Z6854 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R Z4773 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z5427 u93 93),Z1820,Z1820⟩,⟨Z2757,(R Z5784 u106 106),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R Z4006 u102 102),(R Z7145 u99 99),(R u7 Z315 7)⟩,⟨Z1123,(R Z4860 u106 106),Z1123,Z1123⟩,⟨Z2044,(R Z5514 u93 93),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6044,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4359,(R Z7601 u108 108),Z496⟩,⟨(R u57 Z1251 57),Z5242,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2247,(R Z5606 u102 102),Z2247,Z2247⟩,⟨(R u126 Z3303 126),Z6292,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4545 u102 102),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u63 Z1562 63),Z5325,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2461,Z5698,Z2461,Z2461⟩,⟨Z3500,(R (R Z6594 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,Z6905,(R u65 Z69 65)⟩,⟨Z943,(R Z4802 u102 102),Z943,Z943⟩,⟨(R (R Z1870 u108 108) u116 116),Z5447,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2826,Z5824,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R Z7244 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z4886,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2079 u102 102),(R (R Z5536 u93 93) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2963 121),Z6100,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z543,(R Z4409 u93 93),(R (R (R Z7683 u52 52) u108 108) u116 116),Z543⟩,⟨(R u92 Z1317 92),(R Z5262 u102 102),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2263,Z5626,Z2263,Z2263⟩,⟨Z3328,Z6356,Z3328,Z3328⟩⟩,⟨⟨(R Z780 u14 14),(R Z4569 u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z5722 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3548,(R (R (R Z6648 u52 52) u99 99) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R Z6975 u99 99),(R Z165 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4821 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1921 u102 102),(R Z5469 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2854,Z5864,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z370 71),Z4239,(R (R Z7290 u52 52) u116 116),(R u71 Z370 71)⟩,⟨Z1196,(R Z5197 u102 102),Z1196,Z1196⟩,⟨(R u121 Z2128 121),(R Z5559 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z6168,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4470 u102 102),(R Z7791 u108 108),(R Z571 u28 28)⟩,⟨(R u92 Z1426 92),Z5281,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2344 u110 110),Z5647,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,Z6440,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z821 1),Z4603,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1692 65),(R Z5368 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5743 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3594,(R Z6700 u108 108),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z6712 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4630,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1706 u99 99),(R Z5374 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2607 u116 116),(R Z5750 u102 102),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u84 Z187 84),Z3841,Z6986,(R u84 Z187 84)⟩,⟨Z1044,(R Z4827 u102 102),Z1044,Z1044⟩,⟨Z1928,Z5476,Z1928,Z1928⟩,⟨(R Z2872 u127 127),Z5962,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4269 u102 102),(R Z7339 u108 108),(R u1 Z398 1)⟩,⟨(R Z1204 u20 20),Z5205,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2147 46),(R Z5566 u93 93),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3060 121),Z6184,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u92 Z578 92),Z4478,(R (R Z7799 u99 99) u108 108),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5287,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5655 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3388,Z6452,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3663,(R Z6786 u99 99),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),Z4699,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u106 106),Z5405,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2661 u116 116),(R Z5770 u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z290 78),Z3884,(R Z7049 u108 108),(R u78 Z290 78)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4847,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z5499,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2924,Z6010,Z2924,Z2924⟩⟩,⟨⟨Z456,(R Z4327 u102 102),(R (R Z7499 u52 52) u116 116),Z456⟩,⟨(R u84 Z1226 84),(R (R Z5225 u93 93) u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2234,Z5591,Z2234,Z2234⟩,⟨(R u126 Z3204 126),Z6248,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4526 u102 102),(R (R Z7852 u52 52) u116 116),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5313 u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2432,Z5673,Z2432,Z2432⟩,⟨Z3446,Z6524,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3725,(R Z6864 u99 99),(R u1 Z41 1)⟩,⟨Z907,Z4778,Z907,Z907⟩,⟨Z1829,(R Z5433 u106 106),Z1829,Z1829⟩,⟨Z2769,Z5800,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z321 71),(R Z4012 u106 106),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u71 Z321 71)⟩,⟨Z1128,(R Z4865 u106 106),Z1128,Z1128⟩,⟨Z2053,(R Z5519 u93 93),Z2053,Z2053⟩,⟨(R u121 Z2952 121),Z6056,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z512,(R (R Z4379 u93 93) u102 102),(R Z7627 u108 108),Z512⟩,⟨(R u121 Z1271 121),(R Z5248 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,(R Z5612 u106 106),Z2252,Z2252⟩,⟨Z3317,Z6316,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),(R Z4554 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1571 63),(R Z5332 u93 93),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2488,(R (R Z5709 u102 102) u106 106),Z2488,Z2488⟩,⟨Z3517,(R Z6604 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z6924,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z4807,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,(R Z5457 u102 102),Z1885,Z1885⟩,⟨(R u63 Z2833 63),Z5838,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4200 u93 93),Z7262,(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z4892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R Z5542 u93 93) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,Z6116,Z3018,Z3018⟩⟩,⟨⟨Z548,(R Z4429 u106 106),(R Z7717 u99 99),Z548⟩,⟨Z1358,(R Z5268 u106 106),Z1358,Z1358⟩,⟨(R u46 Z2299 46),Z5632,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,Z6392,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z797 78),(R Z4577 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u92 Z1638 92),(R Z5353 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2538 121),(R Z5728 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,(R (R Z6666 u52 52) u116 116),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z6741 u99 99),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4649,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,(R Z5378 u106 106),Z1720,Z1720⟩,⟨(R Z2612 u116 116),(R Z5756 u106 106),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R Z7016 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z4831,Z1053,Z1053⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,⟨(R Z2876 u127 127),Z5972,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4274 u106 106),(R (R Z7421 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),Z5210,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2160 u58 58),(R Z5573 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6208 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z586 92),Z4498,Z7811,(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5294,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2401,(R Z5659 u102 102),Z2401,Z2401⟩,⟨Z3415,Z6472,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R Z6814 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z891 84),Z4716,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1782,(R (R Z5420 u93 93) u102 102),Z1782,Z1782⟩,⟨(R Z2665 u99 99),(R Z5775 u106 106),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),Z3983,(R Z7078 u108 108),(R u7 Z304 7)⟩,⟨Z1105,(R Z4852 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5504,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2928,Z6020,Z2928,Z2928⟩⟩,⟨⟨(R u78 Z467 78),(R Z4332 u106 106),(R (R Z7520 u52 52) u116 116),(R u78 Z467 78)⟩,⟨Z1235,(R Z5232 u93 93),Z1235,Z1235⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5599 u102 102),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u63 Z3231 63),(R Z6268 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4534 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1553,(R Z5317 u106 106),Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u127 127),Z5678,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3471,Z6532,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,(R Z6874 u108 108),(R u65 Z62 65)⟩,⟨Z915,Z4782,Z915,Z915⟩,⟨(R Z1839 u52 52),Z5437,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),Z5809,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4027,(R Z7198 u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),Z4871,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,(R Z5525 u93 93),Z2064,Z2064⟩,⟨(R u121 Z2956 121),(R Z6076 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R Z4390 u93 93),Z7634,Z518⟩,⟨Z1288,Z5253,Z1288,Z1288⟩,⟨Z2256,Z5618,Z2256,Z2256⟩,⟨Z3321,(R Z6334 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z723 7),(R Z4561 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5338 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5713 u102 102) u106 106),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3524,(R (R Z6624 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,Z6931,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),(R Z4813 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,(R Z5461 u102 102),Z1897,Z1897⟩,⟨Z2838,Z5847,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),(R Z4214 u106 106),(R (R Z7274 u99 99) u108 108),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z4898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),(R (R Z5546 u93 93) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),Z6136,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z555,Z4434,(R Z7772 u108 108),Z555⟩,⟨(R Z1365 u28 28),(R Z5272 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,Z5638,Z2308,Z2308⟩,⟨Z3355,Z6404,Z3355,Z3355⟩⟩,⟨⟨Z802,(R Z4582 u106 106),Z802,Z802⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z5733 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6680,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z6755,(R u1 Z16 1)⟩,⟨Z859,Z4667,Z859,Z859⟩,⟨Z1729,Z5384,Z1729,Z1729⟩,⟨Z2632,(R Z5761 u106 106),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R Z7023 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),Z4835,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z5988,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R (R Z7470 u99 99) u108 108),(R u65 Z424 65)⟩,⟨Z1217,Z5216,Z1217,Z1217⟩,⟨Z2196,(R Z5578 u93 93),Z2196,Z2196⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6220 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z615,(R (R Z4514 u102 102) u106 106),(R (R (R (R Z7828 u52 52) u99 99) u108 108) u116 116),Z615⟩,⟨(R u92 Z1443 92),Z5300,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u63 Z2409 63),(R Z5664 u106 106),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3425,(R (R Z6486 u52 52) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,(R Z6835 u108 108),(R u65 Z32 65)⟩,⟨Z897,(R Z4770 u93 93),Z897,Z897⟩,⟨Z1791,(R Z5424 u93 93),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5780 u106 106),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z3999,Z7119,(R u7 Z309 7)⟩,⟨Z1112,(R Z4856 u102 102),Z1112,Z1112⟩,⟨Z2038,(R (R Z5511 u93 93) u106 106),Z2038,Z2038⟩,⟨(R u57 Z2941 57),Z6032,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z483 78),Z4347,(R (R (R Z7562 u52 52) u108 108) u116 116),(R u78 Z483 78)⟩,⟨(R u57 Z1245 57),(R Z5237 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2244,(R Z5603 u102 102),Z2244,Z2244⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6284,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4541 u102 102),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u63 Z1557 63),Z5322,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u46 Z2456 46),Z5690,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3493,Z6584,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R Z6880 u108 108),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z4799 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),Z5441,(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u126 Z2816 126),Z5817,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,Z4038,Z7224,Z334⟩,⟨(R u7 Z1145 7),Z4879,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,(R (R Z5533 u93 93) u102 102),Z2076,Z2076⟩,⟨(R u121 Z2960 121),Z6092,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z535,(R Z4397 u93 93),Z7659,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5259 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2260,Z5622,Z2260,Z2260⟩,⟨Z3325,Z6348,Z3325,Z3325⟩⟩,⟨⟨Z775,(R Z4565 u106 106),Z775,Z775⟩,⟨Z1606,Z5343,Z1606,Z1606⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z5719 u102 102),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3545,(R (R Z6640 u99 99) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,Z6965,(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4818 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,(R Z5466 u106 106),Z1914,Z1914⟩,⟨(R u63 Z2843 63),Z5858,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4227,(R Z7287 u108 108),(R u71 Z367 71)⟩,⟨Z1184,(R Z5194 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2123 121),(R Z5551 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6160,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,Z4449,(R (R (R Z7780 u52 52) u99 99) u116 116),Z564⟩,⟨Z1393,Z5277,Z1393,Z1393⟩,⟨Z2336,Z5643,Z2336,Z2336⟩,⟨Z3373,Z6428,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4595,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5365 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z5738 u102 102),Z2560,Z2560⟩,⟨Z3589,(R Z6692 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z6761,(R u65 Z20 65)⟩,⟨Z881,Z4686,Z881,Z881⟩,⟨Z1754,Z5392,Z1754,Z1754⟩,⟨(R Z2638 u52 52),(R Z5765 u106 106),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z269 u14 14),Z3880,Z7035,(R Z269 u14 14)⟩,⟨Z1077,Z4840,Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z5494,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z6000,Z2908,Z2908⟩⟩,⟨⟨Z440,Z4317,(R Z7483 u108 108),Z440⟩,⟨Z1222,Z5220,Z1222,Z1222⟩,⟨Z2207,(R Z5587 u102 102),Z2207,Z2207⟩,⟨(R u126 Z3199 126),Z6232,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R Z4519 u102 102),(R (R (R Z7844 u52 52) u108 108) u116 116),Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z5305,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2420 63),(R Z5668 u106 106),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3437,(R Z6508 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R Z6856 u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),(R Z4774 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R Z5428 u93 93),Z1822,Z1822⟩,⟨Z2758,(R Z5786 u106 106),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),(R Z4008 u102 102),(R Z7148 u108 108),(R u7 Z316 7)⟩,⟨Z1124,(R Z4861 u106 106),Z1124,Z1124⟩,⟨Z2046,(R Z5515 u93 93),Z2046,Z2046⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6046,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z497,Z4362,Z7602,Z497⟩,⟨(R u57 Z1253 57),Z5243,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,(R Z5608 u106 106),Z2248,Z2248⟩,⟨(R u126 Z3304 126),Z6296,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4546 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1563 63),(R Z5327 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2463,Z5699,Z2463,Z2463⟩,⟨Z3501,(R (R Z6596 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3783,(R Z6910 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R Z4803 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,Z5452,Z1871,Z1871⟩,⟨(R u63 Z2827 63),Z5825,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4043,(R (R Z7246 u52 52) u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z4887,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u102 102),(R (R Z5537 u93 93) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2964 121),Z6102,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4411 u93 93),(R Z7701 u108 108),(R Z544 u79 79)⟩,⟨(R u92 Z1328 92),(R Z5263 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2264,Z5627,Z2264,Z2264⟩,⟨Z3333,Z6358,Z3333,Z3333⟩⟩,⟨⟨(R Z782 u14 14),(R Z4570 u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5347,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z5723 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R Z6652 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3833,Z6976,(R Z166 u20 20)⟩,⟨Z1023,(R Z4822 u93 93),Z1023,Z1023⟩,⟨(R Z1922 u102 102),(R Z5470 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2855,Z5866,Z2855,Z2855⟩⟩,⟨⟨Z387,Z4240,(R (R Z7292 u52 52) u116 116),Z387⟩,⟨Z1197,(R Z5198 u106 106),Z1197,Z1197⟩,⟨Z2138,(R Z5560 u93 93),Z2138,Z2138⟩,⟨(R u121 Z3047 121),Z6172,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z573,(R Z4471 u102 102),(R (R (R Z7792 u52 52) u108 108) u116 116),Z573⟩,⟨(R u92 Z1427 92),Z5282,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2345 u110 110),Z5648,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,(R (R Z6442 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z823 1),Z4607,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),(R Z5369 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5744 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3596,(R (R Z6702 u52 52) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z6724 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4636,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5375 u106 106),Z1712,Z1712⟩,⟨(R Z2608 u116 116),(R Z5753 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z189,Z3854,(R (R Z6990 u52 52) u116 116),Z189⟩,⟨Z1046,(R Z4828 u106 106),Z1046,Z1046⟩,⟨(R u46 Z1929 46),Z5478,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2873 u127 127),Z5964,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4270 u102 102),Z7342,(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5206,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2149 46),(R Z5568 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R Z3069 u127 127),Z6188,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u92 Z580 92),Z4486,(R (R (R Z7801 u52 52) u99 99) u116 116),(R u92 Z580 92)⟩,⟨(R u92 Z1432 92),Z5288,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5656 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,Z6460,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3666,(R Z6789 u108 108),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),Z4702,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5409,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5771 u106 106),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R Z296 u102 102),Z3885,(R (R Z7051 u52 52) u116 116),(R Z296 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4849 u102 102) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5500,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2925 u116 116),Z6012,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z460,(R Z4329 u106 106),Z7503,Z460⟩,⟨(R u84 Z1227 84),(R Z5227 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5592,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u126 Z3206 126),Z6252,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4527 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1544 126),Z5314,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2438,Z5674,Z2438,Z2438⟩,⟨Z3447,(R (R Z6526 u52 52) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R (R Z6865 u99 99) u108 108),(R u1 Z43 1)⟩,⟨Z908,Z4779,Z908,Z908⟩,⟨Z1831,Z5434,Z1831,Z1831⟩,⟨Z2770,Z5804,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z322 71),Z4014,(R Z7169 u108 108),(R u71 Z322 71)⟩,⟨Z1129,(R Z4866 u106 106),Z1129,Z1129⟩,⟨Z2055,(R (R Z5521 u93 93) u102 102),Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z6058,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z514,(R (R Z4381 u93 93) u106 106),(R (R (R Z7628 u52 52) u108 108) u116 116),Z514⟩,⟨(R u121 Z1276 121),Z5249,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z5613 u106 106),Z2253,Z2253⟩,⟨Z3318,(R Z6324 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),(R Z4555 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1572 63),(R Z5334 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2489,(R (R Z5710 u102 102) u106 106),Z2489,Z2489⟩,⟨Z3519,(R Z6614 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z6925 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4809,Z969,Z969⟩,⟨Z1888,(R Z5458 u102 102),Z1888,Z1888⟩,⟨(R u63 Z2834 63),Z5839,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4205,(R (R Z7263 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z4894,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R (R Z5543 u93 93) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6120,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z550,(R Z4430 u106 106),(R Z7723 u108 108),Z550⟩,⟨Z1361,(R Z5269 u106 106),Z1361,Z1361⟩,⟨(R u46 Z2300 46),Z5633,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3351,(R (R Z6394 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z798 78),(R Z4578 u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u92 Z1644 92),Z5355,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u121 Z2541 121),(R Z5729 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,(R (R Z6668 u52 52) u116 116),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R Z6744 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4651,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5379 u106 106),Z1723,Z1723⟩,⟨Z2613,(R Z5757 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R (R Z7018 u99 99) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z4832,Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5483,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2877 u127 127),Z5976,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4275 u106 106),Z7428,(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5211 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2189,(R Z5574 u93 93),Z2189,Z2189⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6212,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z589 92),Z4502,(R (R (R Z7813 u52 52) u108 108) u116 116),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5295,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2402,(R Z5660 u102 102),Z2402,Z2402⟩,⟨Z3417,Z6476,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z6815,(R u65 Z29 65)⟩,⟨(R u84 Z892 84),Z4722,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1787,(R (R Z5421 u93 93) u106 106),Z1787,Z1787⟩,⟨Z2719,(R Z5776 u106 106),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z305 7),Z3986,(R (R Z7080 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1106,(R Z4853 u102 102),Z1106,Z1106⟩,⟨(R Z2024 u99 99),Z5506,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R Z2929 u116 116),(R (R Z6022 u52 52) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u78 Z472 78),Z4334,(R Z7535 u108 108),(R u78 Z472 78)⟩,⟨(R u57 Z1239 57),(R Z5233 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5600 u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6272,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4535 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1554,Z5318,Z1554,Z1554⟩,⟨(R (R Z2453 u79 79) u127 127),Z5687,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3472,Z6572,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R (R Z6876 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z917,Z4787,Z917,Z917⟩,⟨(R Z1843 u52 52),Z5438,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2807 126),Z5811,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4032,Z7199,(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),Z4872,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2073,(R Z5527 u93 93),Z2073,Z2073⟩,⟨(R u121 Z2957 121),Z6080,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R Z4392 u93 93),(R (R Z7641 u52 52) u116 116),Z519⟩,⟨Z1296,Z5255,Z1296,Z1296⟩,⟨Z2257,Z5619,Z2257,Z2257⟩,⟨Z3322,Z6340,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z725 7),(R Z4562 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5340,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5714 u102 102) u106 106),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3528,(R Z6632 u99 99),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,Z6940,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z4815 u93 93) u102 102),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1908,(R Z5462 u102 102),Z1908,Z1908⟩,⟨(R u63 Z2839 63),Z5850,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4218,(R (R (R Z7276 u52 52) u99 99) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z4899,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R (R Z5547 u93 93) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6144 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z557,Z4435,(R (R Z7774 u52 52) u116 116),Z557⟩,⟨(R u92 Z1372 92),(R Z5273 u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2310,Z5639,Z2310,Z2310⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩,⟨⟨Z804,(R Z4583 u106 106),Z804,Z804⟩,⟨(R u1 Z1663 1),Z5361,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z5734 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R (R Z6682 u52 52) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z6756,(R u1 Z17 1)⟩,⟨Z864,Z4673,Z864,Z864⟩,⟨Z1732,Z5387,Z1732,Z1732⟩,⟨(R Z2634 u52 52),(R Z5762 u106 106),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,Z7024,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),Z4836,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1990 7),Z5490,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5994,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R (R (R Z7472 u52 52) u99 99) u116 116),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5217,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2198,(R Z5581 u93 93),Z2198,Z2198⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6224,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4515 u102 102) u106 106),(R (R (R Z7830 u52 52) u99 99) u116 116),(R Z620 u14 14)⟩,⟨Z1458,Z5301,Z1458,Z1458⟩,⟨(R u63 Z2413 63),(R Z5665 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3427,(R (R Z6488 u52 52) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R Z6852 u108 108),(R u65 Z33 65)⟩,⟨Z899,Z4771,Z899,Z899⟩,⟨Z1818,(R Z5425 u93 93),Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5781 u106 106),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4002,Z7137,(R u7 Z310 7)⟩,⟨Z1119,(R Z4857 u102 102),Z1119,Z1119⟩,⟨Z2041,(R Z5512 u93 93),Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z6036,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4349,(R (R Z7566 u52 52) u116 116),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),Z5239,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5604 u102 102),Z2245,Z2245⟩,⟨(R u126 Z3301 126),(R (R Z6286 u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4542 u102 102),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1559,Z5323,Z1559,Z1559⟩,⟨(R u46 Z2458 46),Z5691,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3495,(R Z6588 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R (R Z6883 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),Z4800,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5443 u102 102),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R Z2821 u102 102),Z5819,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z335 7),Z4039,(R (R Z7225 u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z4883,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2077 u102 102),(R (R Z5534 u93 93) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2961 121),(R (R Z6094 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4405 u93 93),Z7661,(R Z540 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5260 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2261,Z5623,Z2261,Z2261⟩,⟨Z3326,Z6352,Z3326,Z3326⟩⟩,⟨⟨Z777,(R Z4566 u106 106),Z777,Z777⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨Z2507,(R Z5720 u102 102),Z2507,Z2507⟩,⟨Z3546,(R Z6644 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z163,Z3828,Z6968,Z163⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z4819 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1919 u102 102),(R Z5467 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2848,Z5860,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z368 71),Z4229,(R (R (R Z7288 u52 52) u108 108) u116 116),(R u71 Z368 71)⟩,⟨Z1186,Z5195,Z1186,Z1186⟩,⟨(R u121 Z2125 121),(R Z5553 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R (R Z6162 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4456,(R (R Z7785 u52 52) u116 116),(R Z569 u28 28)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5278,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2339,Z5644,Z2339,Z2339⟩,⟨Z3375,Z6432,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),(R Z5366 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5740 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3591,(R (R (R Z6694 u52 52) u108 108) u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R (R Z6762 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z882,Z4688,Z882,Z882⟩,⟨(R (R Z1759 u102 102) u106 106),Z5394,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2652,(R Z5766 u106 106),Z2652,Z2652⟩⟩,⟨⟨Z270,Z3881,Z7041,Z270⟩,⟨Z1079,Z4842,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z5495,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2913,(R Z6002 u99 99),Z2913,Z2913⟩⟩,⟨⟨Z443,Z4319,(R (R (R Z7484 u52 52) u108 108) u116 116),Z443⟩,⟨Z1223,(R Z5222 u93 93),Z1223,Z1223⟩,⟨Z2210,(R Z5588 u106 106),Z2210,Z2210⟩,⟨(R u126 Z3200 126),Z6236,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4521 u102 102),(R (R Z7848 u52 52) u116 116),(R u78 Z632 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5307,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2423,(R Z5669 u106 106),Z2423,Z2423⟩,⟨Z3441,Z6512,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,Z6858,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z4775,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R Z5429 u93 93),Z1823,Z1823⟩,⟨Z2761,Z5790,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R Z4009 u106 106),(R (R Z7154 u99 99) u108 108),(R u7 Z317 7)⟩,⟨Z1125,(R Z4862 u106 106),Z1125,Z1125⟩,⟨Z2047,(R Z5516 u93 93),Z2047,Z2047⟩,⟨(R u121 Z2949 121),Z6048,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,(R Z4369 u93 93),(R (R Z7603 u52 52) u116 116),Z499⟩,⟨(R u57 Z1254 57),Z5244,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2249,(R Z5609 u106 106),Z2249,Z2249⟩,⟨(R u126 Z3305 126),Z6300,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4547 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R Z5328 u93 93),Z1565,Z1565⟩,⟨(R u46 Z2465 46),Z5702,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3503,Z6598,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z6916,(R u65 Z71 65)⟩,⟨(R u84 Z947 84),Z4804,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1874,(R (R Z5454 u102 102) u106 106),Z1874,Z1874⟩,⟨Z2828,Z5828,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z339 7),Z4190,Z7247,(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z4889,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2082 u102 102),(R (R Z5538 u93 93) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6104,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4416 u93 93),(R (R Z7703 u52 52) u116 116),(R Z545 u79 79)⟩,⟨Z1339,(R Z5264 u102 102),Z1339,Z1339⟩,⟨Z2295,Z5628,Z2295,Z2295⟩,⟨Z3335,Z6360,Z3335,Z3335⟩⟩,⟨⟨Z783,(R Z4571 u106 106),Z783,Z783⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5348,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),(R Z5725 u102 102),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6656,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3835,Z6979,(R u84 Z181 84)⟩,⟨Z1025,(R Z4823 u93 93),Z1025,Z1025⟩,⟨Z1923,(R Z5471 u106 106),Z1923,Z1923⟩,⟨Z2858,Z5869,Z2858,Z2858⟩⟩,⟨⟨(R u1 Z389 1),Z4241,(R Z7328 u108 108),(R u1 Z389 1)⟩,⟨Z1198,Z5199,Z1198,Z1198⟩,⟨Z2140,(R Z5561 u93 93),Z2140,Z2140⟩,⟨(R u121 Z3048 121),Z6174,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,(R Z4473 u106 106),(R Z7793 u108 108),Z574⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5283,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2346 u110 110),Z5650,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R (R Z6444 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z825 1),Z4610,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z5370 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2592,(R Z5745 u102 102),Z2592,Z2592⟩,⟨Z3608,(R (R Z6704 u52 52) u116 116),Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38719 ok38719)
