import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 909820589526040618) (lf 155653)) (node (lf 1369155863667154988) (lf 1144016568390074426) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 15101206673) (lf 134704133701668) (lf 15101206673) (lf 15101206673)) (node (lf 2040025) (lf 7305793435686459179020) (lf 2040025) (lf 2040025))) (node (node (lf 1695883) (lf 1035947771264024666) (lf 1695883) (lf 1695883)) (node (lf 9224227824150620029082) (lf 125359358771296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 1103496271069052996) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 7969849205141493235732) (lf 3244303) (lf 3244303))) (node (node (lf 14563877015) (lf 837764095804915756) (lf 14563877015) (lf 14563877015)) (node (lf 97322144410151951708749891) (lf 134702925594632) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65427854647335) (lf 936831191234035720) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375425) (lf 7453376400973216923670) (lf 3375425) (lf 3375425))) (node (node (lf 123708011454609) (lf 8043618185729653817398) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564270279) (lf 134700241125398) (lf 14564270279) (lf 14564270279)) (node (lf 1144046262788145326) (lf 972886377069330440) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3391859) (lf 7969903254934091546656) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1204363) (lf 1117019160485757030) (lf 118753564753968) (lf 1204363)) (node (lf 12550824099) (lf 139650862661696) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 134703730999334) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640414) (lf 7674521155976508391444) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 1144008871808172060) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 16643981418) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338137) (lf 1130517869235929162) (lf 6510338137) (lf 6510338137)) (node (lf 3277083) (lf 936830092662407188) (lf 3277083) (lf 3277083))) (node (node (lf 120409073901723) (lf 139649520484396) (lf 120409073901723) (lf 120409073901723)) (node (lf 13490495683) (lf 1103463281961631756) (lf 13490495683) (lf 13490495683)) (node (lf 16175128777) (lf 891800691847462920) (lf 16175128777) (lf 16175128777)) (node (lf 3457353) (lf 7305631313796454940698) (lf 3457353) (lf 3457353))) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415749) (lf 137999044362266) (lf 14027415749) (lf 14027415749)) (node (lf 811059) (lf 666609713215078412) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 1071961172301299748) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630814725) (lf 94568201404460) (lf 7674737355146901635140) (lf 4630814725)) (node (lf 11437512784544503578646) (lf 125357748158536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1130514568553513002) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 7231844334202947633172) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465157) (lf 12482723868) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015911309487) (lf 1144034160576118874) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589619360) (lf 693631310173929480) (lf 140752589619360) (lf 140752589619360)) (node (lf 3326247) (lf 7674566193072293806102) (lf 3326247) (lf 3326247))) (node (node (lf 1946329101) (lf 8264961099116549947444) (lf 1946329101) (lf 1946329101)) (node (lf 12027736550504451858498) (lf 1130512367516958732) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1630363545429098570) (lf 107756703236104) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3162463) (lf 7453376403172240179226) (lf 3162463) (lf 3162463))) (node (node (lf 96218878664867) (lf 9371954895824997842998) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 137999446999072) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 7453160222693544607756) (lf 1728691) (lf 1728691)) (node (lf 139648178380926) (lf 111055640854566) (lf 139648178380926) (lf 139648178380926)))) (node (node (node (lf 1206988891270258692) (lf 12886147136) (lf 972891875030270032) (lf 1206988891270258692)) (node (lf 2040001) (lf 9372026963314640552008) (lf 2040001) (lf 2040001)) (node (lf 1117015867454455960) (lf 138003205521456) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3449251) (lf 909808493555662868) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879251) (lf 17046683676) (lf 118207768879251) (lf 118207768879251)) (node (lf 175926223028256) (lf 134700106678280) (lf 175926223028256) (lf 175926223028256)) (node (lf 1035953273856082082) (lf 81367081844744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473717) (lf 7674611229068567592982) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1130507970007253012) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574799) (lf 114354578391048) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359083) (lf 936836688792305696) (lf 3359083) (lf 3359083))) (node (node (lf 103915460059277) (lf 12483117114) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 134700912590880) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114800375) (lf 7453205258689818394636) (lf 17114800375) (lf 17114800375)) (node (lf 12214919222) (lf 111056983244838) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 548883) (lf 1106026) (lf 909831583300042800) (lf 548883)) (node (lf 3959857203) (lf 8412616123096857378880) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 16845094948) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 7969885229540465754124) (lf 2105595) (lf 2105595))) (node (node (lf 1433759) (lf 126454038610022) (lf 1433759) (lf 1433759)) (node (lf 12953559227) (lf 136354475212896) (lf 12953559227) (lf 12953559227)) (node (lf 52232909938767) (lf 1103512763743715396) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 882786897133862932) (lf 3195157) (lf 3195157))) (node (node (lf 972865490711134356) (lf 105564659515436) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 134703462531080) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 720660604922314760) (lf 16040911075) (lf 16040911075)) (node (lf 3522881) (lf 7674755344256643710998) (lf 3522881) (lf 3522881))) (node (node (lf 8265006124671624741008) (lf 9371783759039157452854) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 972891882211819716) (lf 1130511268676403222) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856716849) (lf 972888576092618760) (lf 62129856716849) (lf 62129856716849)) (node (lf 3375481) (lf 108856349081636) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597603) (lf 1117024658043895920) (lf 7969876249829001691198) (lf 1597603)) (node (lf 29140480991253) (lf 1026926275271098432) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641372183) (lf 134704670638118) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388927) (lf 693635709696950292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5570256915) (lf 12080021532) (lf 5570256915) (lf 5570256915)) (node (lf 69823216672799) (lf 139654620758136) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018337) (lf 1103512764146368586) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 7010456384819777716246) (lf 3244321) (lf 3244321))) (node (node (lf 981886983952621706) (lf 8412724198492798189612) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15369543813) (lf 1103469879031496716) (lf 15369543813) (lf 15369543813)) (node (lf 1892553) (lf 87967238717448) (lf 1892553) (lf 1892553)) (node (lf 3260747) (lf 909811792090529818) (lf 3260747) (lf 3260747))) (node (node (lf 56628540137507) (lf 126456051843126) (lf 56628540137507) (lf 56628540137507)) (node (lf 15906463885) (lf 1130507970409906202) (lf 15906463885) (lf 15906463885)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267)) (node (lf 10201653276) (lf 1071964470836232228) (lf 10201653276) (lf 10201653276)))) (node (node (node (lf 107762072780933) (lf 12080840756) (lf 972885277960503364) (lf 107762072780933)) (node (lf 16577388695) (lf 136352864600136) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769417) (lf 138000118562858) (lf 66526963769417) (lf 66526963769417)) (node (lf 9482770504547611443392) (lf 7969714097152671875092) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 83572884127876) (lf 1116998268757737500) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866527) (lf 9372026978707803340900) (lf 140200551866527) (lf 140200551866527)) (node (lf 6913040483) (lf 76969035268104) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 891795194289356822) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 102266661453876) (lf 4228128799) (lf 4228128799)) (node (lf 118211393167559) (lf 1103500665357533196) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177957) (lf 118753161691144) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 972862188216320026) (lf 3490145) (lf 3490145))) (node (node (lf 6862972516324592599178) (lf 7379562422871689527354) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 134700912214048) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 8781325796003048243212) (lf 2007221) (lf 2007221)) (node (lf 117656804573212) (lf 1071961172301299750) (lf 117656804573212) (lf 117656804573212)))) (node (node (node (lf 11611021453) (lf 13423018056) (lf 11611021453) (lf 11611021453)) (node (lf 34638576050203) (lf 126458199326806) (lf 34638576050203) (lf 34638576050203)) (node (lf 6107586635) (lf 1103489673596534846) (lf 6107586635) (lf 6107586635)) (node (lf 3178761) (lf 7231889370199221420052) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 7379508371979579588652) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691421857) (lf 134700509380616) (lf 106115691421857) (lf 106115691421857)) (node (lf 195719848542244) (lf 936830091722391560) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522871) (lf 936831191234248726) (lf 3522871) (lf 3522871))) (node (node (lf 35736342749213) (lf 12080463924) (lf 35736342749213) (lf 35736342749213)) (node (lf 48933703852101) (lf 1130514567077117972) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 891817184522125320) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539307) (lf 891800691847594016) (lf 3539307) (lf 3539307))) (node (node (lf 129753983303820) (lf 8043744288718243676218) (lf 129753983303820) (lf 129753983303820)) (node (lf 1513262256791076936) (lf 16844636196) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114783927) (lf 891789696731217932) (lf 17114783927) (lf 17114783927)) (node (lf 102263910383674) (lf 118753564753958) (lf 102263910383674) (lf 102263910383674))))) (node (node (node (node (lf 1138821) (lf 981902375571374166) (lf 972885277557686320) (lf 1138821)) (node (lf 3959840803) (lf 117660629778496) (lf 3959840803) (lf 3959840803)) (node (lf 12470404365078690807826) (lf 16442064934) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105581) (lf 5903633724897170210836) (lf 2105581) (lf 2105581))) (node (node (lf 10805715085) (lf 837764092583575580) (lf 10805715085) (lf 10805715085)) (node (lf 12685058221) (lf 131956697071716) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 1103496271203270726) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 7969885233938512265236) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 117659287601196) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 134704133701640) (lf 15235375299) (lf 15235375299)) (node (lf 16577781959) (lf 936833390257324040) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 7969930271034297679894) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 8265006136212335362102) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1103496267982045206) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194349) (lf 114355518177288) (lf 16175194349) (lf 16175194349)) (node (lf 3473785) (lf 891806189405683748) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 117657945423900) (lf 891817186132803646) (lf 1409359877)) (node (lf 12685058197) (lf 1080969471202246720) (lf 12685058197) (lf 12685058197)) (node (lf 119311441649815) (lf 134706147213350) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 7453178241490100633620) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10403111059) (lf 837769590141796380) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070832541726) (lf 9150666042126304673878) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332287299617) (lf 138002668699728) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227941) (lf 7969687076654419230742) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 8855473077860397006892) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834058006599) (lf 134699569954828) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040037) (lf 107756703219720) (lf 2040037) (lf 2040037)) (node (lf 3211601) (lf 7453250302382673575962) (lf 3211601) (lf 3211601))) (node (node (lf 1324114369164140578) (lf 139650191573046) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 129756332376260) (lf 1130512368456482842) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023651) (lf 7969660049559096819724) (lf 2023651) (lf 2023651)) (node (lf 105563317919808) (lf 1071965570347876388) (lf 105563317919808) (lf 105563317919808)))) (node (node (node (lf 145140366778372) (lf 12215058486) (lf 909835982688829510) (lf 145140366778372)) (node (lf 12953510041) (lf 9371927884122838220872) (lf 12953510041) (lf 12953510041)) (node (lf 136904298930391) (lf 134703328297008) (lf 136904298930391) (lf 136904298930391)) (node (lf 3219847) (lf 891794094777729044) (lf 3219847) (lf 3219847))) (node (node (lf 98966248267908) (lf 14362001436) (lf 98966248267908) (lf 98966248267908)) (node (lf 9371810785588751548590) (lf 9150666050922397696102) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6913024067) (lf 936825693675814920) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 82469680611350) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 105565196386356) (lf 6375596059) (lf 6375596059)) (node (lf 7896134315035445444742) (lf 1130534357749841932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 882798990016725000) (lf 15906676909) (lf 15906676909)) (node (lf 3391845) (lf 87964151742496) (lf 3391845) (lf 3391845))) (node (node (lf 837765199679471754) (lf 9150449853951027707962) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 1130511269347491872) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479)) (node (lf 11543863340) (lf 1071964470836232230) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 18120032286) (lf 15302066276) (lf 18120032286) (lf 18120032286)) (node (lf 1414162721943142426) (lf 139652339056726) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 137453652033738) (lf 1130514569895690302) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293449) (lf 882786895388868628) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 100067101294636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 16441966600) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 693636807732150280) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3473723) (lf 7969849206241004863510) (lf 3473723) (lf 3473723))) (node (node (lf 1297089471455674396) (lf 9150566944242804670516) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12101460473106039095364) (lf 1130488178931875862) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203907735783) (lf 891820483057057800) (lf 140203907735783) (lf 140203907735783)) (node (lf 3285391) (lf 7453340377673756033056) (lf 3285391) (lf 3285391))) (node (node (lf 12819226795) (lf 981886980462428218) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 134702925594660) (lf 14027448521) (lf 14027448521)) (node (lf 9372063017957162926262) (lf 7305676342096147333132) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 105562445267008) (lf 7453340383171314171946) (lf 105562445267008) (lf 105562445267008))))) (node (node (node (node (lf 1138823) (lf 1117010364392734806) (lf 108857959956528) (lf 1138823)) (node (lf 12148170899) (lf 126456722931776) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 134703328296998) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 675621311187435540) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 963864884028997660) (lf 1204243) (lf 1204243)) (node (lf 35738356244511) (lf 131956831289446) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424664121374) (lf 138001997611078) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 7969903248337021779988) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033204142098) (lf 126455380754476) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 55530236715013) (lf 16442441736) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175128805) (lf 765699900402040840) (lf 16175128805) (lf 16175128805)) (node (lf 3227975) (lf 720660605190799386) (lf 3227975) (lf 3227975))) (node (node (lf 124256760709283) (lf 8043681236124437119030) (lf 124256760709283) (lf 124256760709283)) (node (lf 12175328519692063694914) (lf 1103469879971020826) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1153054011731837136) (lf 5534689831825006821388) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3219847) (lf 118753161773092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 139648178307100) (lf 7969930293024530235454) (lf 2483134469)) (node (lf 34638307581975) (lf 9372062987713613070400) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 1130507971483648042) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249067233) (lf 720657306790133780) (lf 17249067233) (lf 17249067233))) (node (node (lf 14161240211) (lf 963870381587218460) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117051) (lf 8855473103149164445786) (lf 140200686117051) (lf 140200686117051)) (node (lf 141302345441441) (lf 1130534362850115672) (lf 141302345441441) (lf 141302345441441)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559))) (node (node (lf 1946378253) (lf 9372026947921477763116) (lf 1946378253) (lf 1946378253)) (node (lf 56630687883331) (lf 137998104920076) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040009) (lf 118753161674760) (lf 2040009) (lf 2040009)) (node (lf 3342675) (lf 7453340374375221149722) (lf 3342675) (lf 3342675))) (node (node (lf 1342104577746755618) (lf 8265123229802647207990) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 129756332327052) (lf 134700509937690) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056403) (lf 675616912335618060) (lf 2056403) (lf 2056403)) (node (lf 117657945825366) (lf 118753564753956) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 1269899) (lf 12483493946) (lf 8781623065464292442182) (lf 1269899)) (node (lf 1581237) (lf 8855473093253559795784) (lf 1581237) (lf 1581237)) (node (lf 136904298930329) (lf 138002265882672) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293443) (lf 765693303332323348) (lf 3293443) (lf 3293443))) (node (node (lf 1252047977422446610) (lf 15435874332) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9371806279240076607646) (lf 1144050653250650218) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369789635) (lf 693635708220506120) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 936831191234166806) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 137998641709076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574827) (lf 104457765781512) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359079) (lf 936836688792289312) (lf 3359079) (lf 3359079))) (node (node (lf 24741897609229) (lf 119859250413626) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1130514567882424352) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 720652908743622668) (lf 8523800631) (lf 8523800631)) (node (lf 1116987274648551468) (lf 108857959956518) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1433745) (lf 16644243576) (lf 1433745) (lf 1433745)) (node (lf 105015911276699) (lf 14630600794) (lf 105015911276699) (lf 105015911276699)) (node (lf 794715) (lf 138001460740158) (lf 794715) (lf 794715)) (node (lf 3244301) (lf 972858889278455828) (lf 3244301) (lf 3244301))) (node (node (lf 10268893333) (lf 7379535393577343860780) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 134701583253512) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 82466593488904) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244351) (lf 7674728322658879438870) (lf 3244351) (lf 3244351))) (node (node (lf 123705863954585) (lf 9372026952319524274228) (lf 123705863954585) (lf 123705863954585)) (node (lf 119310502125765) (lf 137998775910422) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203773452463) (lf 107758448312328) (lf 140203773452463) (lf 140203773452463)) (node (lf 3441009) (lf 7453376406470775062560) (lf 3441009) (lf 3441009))) (node (node (lf 62126769446957) (lf 1035930175990972474) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206729) (lf 134703462531108) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161176) (lf 7305766414088694906892) (lf 206716307161176) (lf 206716307161176)) (node (lf 963880280480464968) (lf 7674737340853250474026) (lf 963880280480464968) (lf 963880280480464968)))))) (node (node (node (node (node (lf 286725) (lf 15033524320) (lf 8781559999676346351658) (lf 286725)) (node (lf 167133284139057) (lf 9372026955618059157562) (lf 167133284139057) (lf 167133284139057)) (node (lf 16174948497) (lf 138002668584996) (lf 16174948497) (lf 16174948497)) (node (lf 2089211) (lf 7969876222341210996748) (lf 2089211) (lf 2089211))) (node (node (lf 1302663) (lf 119856968843354) (lf 1302663) (lf 1302663)) (node (lf 9224227824150619963546) (lf 126458870415456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 1103500669115629636) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260687) (lf 7305793440084505690132) (lf 3260687) (lf 3260687))) (node (node (lf 10805780629) (lf 8855274919476792344620) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 138001460477960) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 972859988789870600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408193) (lf 7674737329858134196246) (lf 3408193) (lf 3408193))) (node (node (lf 864779649745617040) (lf 8264979114614571089974) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14027399365) (lf 137998776008726) (lf 14027399365) (lf 14027399365)) (node (lf 9372026984762097385646) (lf 108857959956488) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3424627) (lf 7969930276531855818784) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 136348502524010) (lf 1071975465952673840) (lf 1597579)) (node (lf 12550824083) (lf 981890278997311552) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 138002265882662) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563640382) (lf 7969669061156398088212) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3422740499) (lf 819754091852234780) (lf 3422740499) (lf 3422740499)) (node (lf 34638576148511) (lf 17046683754) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510338129) (lf 1103500669518282826) (lf 6510338129) (lf 6510338129)) (node (lf 3293467) (lf 972858889681436692) (lf 3293467) (lf 3293467))) (node (node (lf 120409073868947) (lf 8486484153190006341676) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369543875) (lf 1130484879725854732) (lf 15369543875) (lf 15369543875)) (node (lf 1974503) (lf 909815090625380360) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 7453205266386399789082) (lf 3162443) (lf 3162443))) (node (node (lf 55528894275589) (lf 119858981978166) (lf 55528894275589) (lf 55528894275589)) (node (lf 15906513099) (lf 1130496975293464602) (lf 15906513099) (lf 15906513099)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3441023) (lf 891820483057057828) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 1080958478770372652) (lf 7969885260326791331908) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 126457259802696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348809) (lf 1130517867088445482) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952545) (lf 7305631310497920057364) (lf 17248952545) (lf 17248952545))) (node (node (lf 1243008891726479364) (lf 1116994970222805020) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911309471) (lf 9372026973210245202010) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589553824) (lf 720652908340805640) (lf 140752589553824) (lf 140752589553824)) (node (lf 3162411) (lf 7969714098252183502870) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 819754095341912116) (lf 1302559) (lf 1302559)) (node (lf 12027736550504854519879) (lf 1103492968776024076) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1630363545429098538) (lf 108856349081608) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277151) (lf 7674737332057157451802) (lf 3277151) (lf 3277151))) (node (node (lf 102816082665643) (lf 1116992771199942710) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 134700912132128) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 7674521151578461880332) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 98965106622492) (lf 118753161773094) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 147336437276676) (lf 963875883574804544) (lf 8781623070961850581072) (lf 147336437276676)) (node (lf 2039961) (lf 119861129461846) (lf 2039961) (lf 2039961)) (node (lf 1794139) (lf 16845094960) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 936830091722539028) (lf 3482023) (lf 3482023))) (node (node (lf 100615985504407) (lf 1117012562409111580) (lf 100615985504407) (lf 100615985504407)) (node (lf 1441187619047604256) (lf 137998641561608) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 882786895388639240) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7969759134248457289750) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 123157382692916) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1103489670777962516) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 118753161773064) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 972865486348140576) (lf 3391851) (lf 3391851))) (node (node (lf 130303739125901) (lf 131953878499386) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 137999447474208) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712130775) (lf 7969714092754625363980) (lf 16712130775) (lf 16712130775)) (node (lf 1116992772206690358) (lf 1071967769371164710) (lf 1116992772206690358) (lf 1116992772206690358))))) (node (node (node (node (lf 548899) (lf 16107233392) (lf 1071961172301299760) (lf 548899)) (node (lf 3557187619) (lf 900825485704495168) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 134706147213348) (lf 6107619411) (lf 6107619411)) (node (lf 2056429) (lf 891789698342109196) (lf 2056429) (lf 2056429))) (node (node (lf 1695903) (lf 139648178307178) (lf 1695903) (lf 1695903)) (node (lf 12685107381) (lf 139653010145376) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 1130534361507938372) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 8781532965983954173972) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 138001997414408) (lf 13624729795) (lf 13624729795)) (node (lf 15504007367) (lf 882790193923571720) (lf 15504007367) (lf 15504007367)) (node (lf 3547567) (lf 7969903249436533407766) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 7379562420672666271798) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1103490770423824406) (lf 1663051) (lf 1663051)) (node (lf 202317723713616) (lf 111056983244808) (lf 202317723713616) (lf 202317723713616)) (node (lf 3408249) (lf 111055640772644) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7158066364012550996100) (lf 94568200896540) (lf 7453376422963449479230) (lf 7158066364012550996100)) (node (lf 169328347856932) (lf 9371972915721065496640) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441748167) (lf 138003205521446) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153061709118619886) (lf 7010456383720266088468) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10134659219) (lf 1080962874132037660) (lf 10134659219) (lf 10134659219)) (node (lf 11732417495893935570974) (lf 1035945569153761366) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 53332689952801) (lf 1130534361910591562) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 7305604289999667413014) (lf 3277089) (lf 3277089))) (node (node (lf 981886983751221386) (lf 8486511174787770613804) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1026930679425286276) (lf 1130491476795719692) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712081637) (lf 93461307228168) (lf 16712081637) (lf 16712081637)) (node (lf 3293515) (lf 891797393312628762) (lf 3293515) (lf 3293515))) (node (node (lf 161631833481250) (lf 12214681654) (lf 161631833481250) (lf 161631833481250)) (node (lf 15906513093) (lf 1103489671180615706) (lf 15906513093) (lf 15906513093)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251)) (node (lf 94568201642028) (lf 909835981346619428) (lf 94568201642028) (lf 94568201642028)))) (node (node (node (lf 1237127) (lf 98966247915572) (lf 8781623064364780814404) (lf 1237127)) (node (lf 1107989974220161174) (lf 139651399532616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054346977352) (lf 1130534359763107882) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3162371) (lf 720657310548230164) (lf 3162371) (lf 3162371))) (node (node (lf 98966248267922) (lf 1144019866924613660) (lf 98966248267922) (lf 98966248267922)) (node (lf 140200551833775) (lf 1080990361923174502) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181475939) (lf 882782497342062600) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 909809593067274262) (lf 3309867) (lf 3309867))) (node (node (lf 6375612447) (lf 8264979113515059462196) (lf 6375612447) (lf 6375612447)) (node (lf 127008023060679) (lf 134699570413580) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 6308544520) (lf 1974509) (lf 1974509)) (node (lf 3514795) (lf 8781623041275036631066) (lf 3514795) (lf 3514795))) (node (node (lf 783720904639398026) (lf 105565599039546) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 137999447097376) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 693631310979350540) (lf 2023543) (lf 2023543)) (node (lf 123154362794012) (lf 891820483057057830) (lf 123154362794012) (lf 123154362794012)))) (node (node (node (lf 11610988677) (lf 14362542166) (lf 11610988677) (lf 11610988677)) (node (lf 1414164371814629418) (lf 14362165334) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586587) (lf 1130511271360757822) (lf 6107586587) (lf 6107586587)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529))) (node (node (lf 118209782210711) (lf 98967589650476) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575585) (lf 137999044263944) (lf 12953575585) (lf 12953575585)) (node (lf 1603336999258325028) (lf 972858889278226440) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 972859988790083606) (lf 3359035) (lf 3359035))) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120437257) (lf 1130517865612050452) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666995278) (lf 909831583300042760) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3162479) (lf 909815090625511456) (lf 3162479) (lf 3162479))) (node (node (lf 1062952877763674252) (lf 9371909862027747311674) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271052884099144) (lf 138000118136868) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16577781975) (lf 909804095509135372) (lf 16577781975) (lf 16577781975)) (node (lf 12886007872) (lf 1071975465952673830) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 1204357) (lf 1008923973335646294) (lf 909835981346619440) (lf 1204357)) (node (lf 3959840787) (lf 119859653066816) (lf 3959840787) (lf 3959840787)) (node (lf 14698602707) (lf 16844718118) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 675621310382129172) (lf 2105533) (lf 2105533))) (node (node (lf 14026940557) (lf 864785690750451740) (lf 14026940557) (lf 14026940557)) (node (lf 864795044787683500) (lf 136354743648356) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 69825364418639) (lf 1130517868967493702) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 891794096388620308) (lf 3227927) (lf 3227927))) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 138002668584968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 972862187813158920) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 936831192174034966) (lf 3227973) (lf 3227973))) (node (node (lf 6644097059) (lf 864791191127326774) (lf 6644097059) (lf 6644097059)) (node (lf 1486237360290619458) (lf 1130517865746268182) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 16175194321) (lf 1071971067906097160) (lf 16175194321) (lf 16175194321)) (node (lf 3506553) (lf 909820588183601188) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 125354526933020) (lf 7674755366246876266558) (lf 2483101701)) (node (lf 1098981675319574676) (lf 1116998268758081600) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415255) (lf 138004682096678) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678910) (lf 7674539170375017906196) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12013723795) (lf 864791188308672540) (lf 12013723795) (lf 12013723795)) (node (lf 106115691405495) (lf 9372062999808240975958) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738332016672) (lf 1130534362313244752) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3260709) (lf 693636812295585814) (lf 3260709) (lf 3260709))) (node (node (lf 2214830107) (lf 9371981911925203976236) (lf 2214830107) (lf 2214830107)) (node (lf 56630151028807) (lf 137998104838156) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876169) (lf 108856349065224) (lf 1876169) (lf 1876169)) (node (lf 3244369) (lf 891797393312710682) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 1130514567479771162) (lf 114362766885004) (lf 114362766885004)) (node (lf 2023635) (lf 666609716973174796) (lf 2023635) (lf 2023635)) (node (lf 109961364430920) (lf 936859778536783908) (lf 109961364430920) (lf 109961364430920)))) (node (node (node (lf 145140366778372) (lf 100065759543350) (lf 7969930297422576746566) (lf 145140366778372)) (node (lf 1499289) (lf 1026930673317609544) (lf 1499289) (lf 1499289)) (node (lf 123709622509721) (lf 138001863180336) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227907) (lf 909808493555646484) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 14630469660) (lf 1237015) (lf 1237015)) (node (lf 9371810785588751548574) (lf 9372063008604333998182) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6913024035) (lf 972854491231649800) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 882787994900414486) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 8265006135112823734324) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 1103464382010146836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941677) (lf 891806189405683720) (lf 1941677) (lf 1941677)) (node (lf 3424613) (lf 855771894291660832) (lf 3424613) (lf 3424613))) (node (node (lf 1417261) (lf 9371810782835944980538) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1103490771094913056) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7453178237092054122508) (lf 8121147447) (lf 8121147447)) (node (lf 963864887317676076) (lf 909835981346619430) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1187979) (lf 15436284006) (lf 1187979) (lf 1187979)) (node (lf 105016045559963) (lf 123159932829786) (lf 105016045559963) (lf 105016045559963)) (node (lf 137453652033690) (lf 1103496270666399806) (lf 137453652033690) (lf 137453652033690)) (node (lf 3326217) (lf 891794094777827348) (lf 3326217) (lf 3326217))) (node (node (lf 7896026205551489900678) (lf 819749697295401004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4765294659) (lf 16844619784) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 720658405899026440) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 855766398881218582) (lf 3522875) (lf 3522875))) (node (node (lf 1297089473536073758) (lf 9150593965840568942644) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12101460473106039095304) (lf 1103469879702585366) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203907735759) (lf 909834881834975240) (lf 140203907735759) (lf 140203907735759)) (node (lf 3309935) (lf 7305793446681575456800) (lf 3309935) (lf 3309935))) (node (node (lf 16040452267) (lf 8855419042361449857082) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 138001460477988) (lf 15101206735) (lf 15101206735)) (node (lf 2039929) (lf 7453250294686092181516) (lf 2039929) (lf 2039929)) (node (lf 1116998269764829248) (lf 7969849217236121141290) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1204359) (lf 1144031962157006934) (lf 936859778536783920) (lf 1204359)) (node (lf 12550856883) (lf 12885770304) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 138001863180326) (lf 14698569875) (lf 14698569875)) (node (lf 1153058959936815292) (lf 7231799298206673846292) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1543675923) (lf 1035922479140667420) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956091) (lf 136354877866086) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424395685918) (lf 1103512763877933126) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162395) (lf 909808494898135060) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501156891) (lf 11543593004) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1459205866317692932) (lf 16845094920) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15504023753) (lf 87964151709704) (lf 15504023753) (lf 15504023753)) (node (lf 3260743) (lf 720660605325017114) (lf 3260743) (lf 3260743))) (node (node (lf 29140078338083) (lf 8486403093894271664182) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698537163) (lf 1130491477735243802) (lf 14698537163) (lf 14698537163)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 891817184522125348) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 11543969836) (lf 936853182406590526) (lf 4630618117)) (node (lf 65425170161703) (lf 117661166649416) (lf 65425170161703) (lf 65425170161703)) (node (lf 9076770979996205891734) (lf 1130511270018580522) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249067201) (lf 6272613642368306118676) (lf 17249067201) (lf 17249067201))) (node (node (lf 7748434236364146507923) (lf 1116992771199516700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117047) (lf 9371981937213971415130) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 138004682096734) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 7231844335302459260950) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 7379517383576880857140) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687948871) (lf 1130507969470382092) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664420122824) (lf 130849265975304) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3277145) (lf 7969849208440028119066) (lf 3277145) (lf 3277145))) (node (node (lf 1342130966025822242) (lf 981884781439172662) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1695823) (lf 137999044821018) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 675616912469835788) (lf 2056371) (lf 2056371)) (node (lf 123155503964256) (lf 1071975465952673828) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 1400971) (lf 981886983549435962) (lf 936859779476357194) (lf 1400971)) (node (lf 1482905) (lf 9371981927318366765128) (lf 1482905) (lf 1482905)) (node (lf 1117015867454570696) (lf 134704133701680) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3318163) (lf 81367081992212) (lf 3318163) (lf 3318163))) (node (node (lf 1252047979033116695) (lf 868380) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1581121) (lf 9372063014101892137072) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 720657306387382280) (lf 15369789603) (lf 15369789603)) (node (lf 3375413) (lf 972859988790001686) (lf 3375413) (lf 3375413))) (node (node (lf 10805829783) (lf 8855337974269622157364) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 134700106907668) (lf 1646665) (lf 1646665)) (node (lf 62129856929871) (lf 107756703318024) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408231) (lf 87964151758880) (lf 3408231) (lf 3408231))) (node (node (lf 26941055082509) (lf 123157785346106) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 1103496268653133856) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7010483400919983849484) (lf 7986798679) (lf 7986798679)) (node (lf 12080701492) (lf 1071965570347876390) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 1695889) (lf 17046896766) (lf 1695889) (lf 1695889)) (node (lf 105015911211163) (lf 131956025983066) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 1130534361105285182) (lf 745501) (lf 745501)) (node (lf 3293453) (lf 7305766418486741418004) (lf 3293453) (lf 3293453))) (node (node (lf 119307280507029) (lf 102266124582956) (lf 119307280507029) (lf 119307280507029)) (node (lf 5570617411) (lf 138000118136840) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 882787994900283400) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277119) (lf 7969876227838769135638) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454623) (lf 7379535399074901999670) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512069) (lf 134700241043478) (lf 13490512069) (lf 13490512069)) (node (lf 1144046262788341966) (lf 1071964470836232200) (lf 1144046262788341966) (lf 1144046262788341966)) (node (lf 3457393) (lf 7674737335355692335136) (lf 3457393) (lf 3457393))) (node (node (lf 167130062790700) (lf 8855473085556978401338) (lf 167130062790700) (lf 167130062790700)) (node (lf 16174948553) (lf 138001997414436) (lf 16174948553) (lf 16174948553)) (node (lf 25233924184) (lf 7453340366678639755276) (lf 25233924184) (lf 25233924184)) (node (lf 1117002667811340360) (lf 7969885246033140170794) (lf 1117002667811340360) (lf 1117002667811340360)))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 972870984309342250) (lf 548869)) (node (lf 1466419) (lf 9372062984415078187066) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 134704670638116) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056411) (lf 7453376395475658784780) (lf 2056411) (lf 2056411))) (node (node (lf 1433735) (lf 1144034162321113178) (lf 1433735) (lf 1433735)) (node (lf 9224218816401005428890) (lf 15033253984) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 134703328510020) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 7453367392674450538516) (lf 3293455) (lf 3293455))) (node (node (lf 14563877013) (lf 9371783753541599313964) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 134703328296968) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 82469680496648) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 7969885235038023893014) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837821472912) (lf 837769593363054646) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564270277) (lf 1130507970141470742) (lf 14564270277) (lf 14564270277)) (node (lf 1144045712428351662) (lf 1071965570347876360) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3473779) (lf 936836689732173856) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 139647037456490) (lf 7305793463174249873470) (lf 1335443)) (node (lf 6863008549520194945170) (lf 9371927879724791709760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 134704133701670) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563509310) (lf 8781325800401094754324) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5570224147) (lf 837768490630152220) (lf 5570224147) (lf 5570224147)) (node (lf 69823216705591) (lf 136355548954736) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 134703731163210) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 8781623037976501747732) (lf 3178785) (lf 3178785))) (node (node (lf 837756402512576650) (lf 981879283881033772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369576645) (lf 1103466580496564236) (lf 15369576645) (lf 15369576645)) (node (lf 16711999689) (lf 936836688792256520) (lf 16711999689) (lf 16711999689)) (node (lf 3195211) (lf 7969714100451206758426) (lf 3195211) (lf 3195211))) (node (node (lf 10773348923200854310916) (lf 123157516910646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027415693) (lf 134700509560858) (lf 14027415693) (lf 14027415693)) (node (lf 2023669) (lf 666609713886167052) (lf 2023669) (lf 2023669)) (node (lf 3473791) (lf 909834881834975268) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221601413) (lf 1144008873553674284) (lf 891820484667686980) (lf 13221601413)) (node (lf 12282388631) (lf 13422641224) (lf 12282388631) (lf 12282388631)) (node (lf 66526963769431) (lf 1103500667370799146) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248952513) (lf 7453205263087864905748) (lf 17248952513) (lf 17248952513))) (node (node (lf 1243022085866012676) (lf 1144016568389681180) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 140200551866551) (lf 9372063002007264231514) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214162190496) (lf 76968229961736) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195179) (lf 720658410059857942) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 8855256909476329340980) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504854511682) (lf 1130514566540247052) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1630363545428901930) (lf 111055640772616) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3318163) (lf 7969885237237047148570) (lf 3318163) (lf 3318163))) (node (node (lf 102815948431523) (lf 1144014369366818870) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 137999447015456) (lf 5302214727) (lf 5302214727)) (node (lf 2040053) (lf 7969669056758351577100) (lf 2040053) (lf 2040053)) (node (lf 1105948) (lf 891817184522125350) (lf 1105948) (lf 1105948)))) (node (node (node (lf 147337511018500) (lf 105563317682240) (lf 1071975465952723032) (lf 147337511018500)) (node (lf 1116998272919437464) (lf 123159664394326) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6376087627) (lf 134706147213360) (lf 6376087627) (lf 6376087627)) (node (lf 3547567) (lf 972858889278373908) (lf 3547567) (lf 3547567))) (node (node (lf 118208171548823) (lf 1144050653250650140) (lf 118208171548823) (lf 118208171548823)) (node (lf 175926222913568) (lf 134700240912392) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 891794094777597960) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 891795194289455126) (lf 3359031) (lf 3359031))) (node (node (lf 855771900802187414) (lf 125356405981236) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 44535120453641) (lf 1103490770289606676) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833871) (lf 6308626440) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 7305676353091263610912) (lf 3441003) (lf 3441003))) (node (node (lf 103365704237196) (lf 136351925076026) (lf 103365704237196) (lf 103365704237196)) (node (lf 62128917192783) (lf 1130534359092019232) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783975) (lf 720652912501719052) (lf 17114783975) (lf 17114783975)) (node (lf 981886982677020730) (lf 972891874627551270) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 1161964990027153412) (lf 16107266160) (lf 891820483057057840) (lf 1161964990027153412)) (node (lf 3557187603) (lf 8855337980866691924032) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 138004682096676) (lf 5839151171) (lf 5839151171)) (node (lf 2056381) (lf 7969903243938975268876) (lf 2056381) (lf 2056381))) (node (node (lf 1695919) (lf 1144046256949018736) (lf 1695919) (lf 1695919)) (node (lf 12685107373) (lf 126459138850916) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938719) (lf 1103492972668338246) (lf 52232909938719) (lf 52232909938719)) (node (lf 3277077) (lf 7453376399873705295892) (lf 3277077) (lf 3277077))) (node (node (lf 32437673631771) (lf 8043681230626878980140) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 134703730999304) (lf 14161600707) (lf 14161600707)) (node (lf 16577847527) (lf 891797393312530440) (lf 16577847527) (lf 16577847527)) (node (lf 3457347) (lf 909809594409762838) (lf 3457347) (lf 3457347))) (node (node (lf 2617548835) (lf 105565330604086) (lf 2617548835) (lf 2617548835)) (node (lf 58829174300739) (lf 1130512368188047382) (lf 58829174300739) (lf 58829174300739)) (node (lf 202317723713584) (lf 1071967769371164680) (lf 202317723713584) (lf 202317723713584)) (node (lf 3424633) (lf 118753161691172) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1089541) (lf 100065759117340) (lf 7674737351848366751806) (lf 1089541)) (node (lf 169328347856916) (lf 1035933474525855808) (lf 169328347856916) (lf 169328347856916)) (node (lf 119311441748119) (lf 16442441766) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445881521099734106302) (lf 7231817312605183361044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403094675) (lf 1116991671687872540) (lf 10403094675) (lf 10403094675)) (node (lf 11732696719620923932702) (lf 9150621006130030886998) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 6510288929) (lf 1103500669920936016) (lf 6510288929) (lf 6510288929)) (node (lf 3178789) (lf 7453178242589612261398) (lf 3178789) (lf 3178789))) (node (node (lf 8043618172539877081226) (lf 9150593961442522431532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 134699569938444) (lf 1630279) (lf 1630279)) (node (lf 16175112393) (lf 3221520392) (lf 16175112393) (lf 16175112393)) (node (lf 3342667) (lf 909811792090546202) (lf 3342667) (lf 3342667))) (node (node (lf 161635054706722) (lf 131953610063926) (lf 161635054706722) (lf 161635054706722)) (node (lf 14027366541) (lf 1130511268944838682) (lf 14027366541) (lf 14027366541)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219)) (node (lf 98966248153140) (lf 936857579513495588) (lf 98966248153140) (lf 98966248153140)))) (node (node (node (lf 1630343) (lf 837769596450062390) (lf 7674755370644922777670) (lf 1630343)) (node (lf 1499317) (lf 8265105225299742343240) (lf 1499317) (lf 1499317)) (node (lf 1549304248956297288) (lf 134702925594672) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3187075) (lf 8781370836397368541204) (lf 3187075) (lf 3187075))) (node (node (lf 810731505810817156) (lf 13422362652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551833759) (lf 1117019159479009382) (lf 140200551833759) (lf 140200551833759)) (node (lf 6778806339) (lf 891789696731021320) (lf 6778806339) (lf 6778806339)) (node (lf 3440941) (lf 936831191234150422) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 8855274923874838855732) (lf 2080595991) (lf 2080595991)) (node (lf 127008023044291) (lf 137998105296908) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175177901) (lf 130849265991688) (lf 16175177901) (lf 16175177901)) (node (lf 3539297) (lf 87963480653856) (lf 3539297) (lf 3539297))) (node (node (lf 837765199746654346) (lf 8043645209526441345082) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1130507970812559392) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 7010456379322219577356) (lf 8523817079) (lf 8523817079)) (node (lf 9329000476) (lf 909834881834975270) (lf 9329000476) (lf 9329000476)))) (node (node (node (lf 774698310208405636) (lf 14630977626) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1414164371814629402) (lf 131955757547606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107521051) (lf 1103490773108179006) (lf 6107521051) (lf 6107521051)) (node (lf 3227913) (lf 7674611227969055965204) (lf 3227913) (lf 3227913))) (node (node (lf 6715326495144419672198) (lf 8855247897879028072492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953559201) (lf 134700912082952) (lf 12953559201) (lf 12953559201)) (node (lf 15369789637) (lf 81370168852488) (lf 15369789637) (lf 15369789637)) (node (lf 3391803) (lf 7305766419586253045782) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 136351522422836) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 137998642167828) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541573198) (lf 936853181466918920) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3244399) (lf 972865486348222496) (lf 3244399) (lf 3244399))) (node (node (lf 1062952877763674252) (lf 8265123232001670463546) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271053890756686) (lf 16442064932) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577781943) (lf 891789696731234316) (lf 16577781943) (lf 16577781943)) (node (lf 12886040640) (lf 891806189405732906) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 1335429) (lf 1035945571099918422) (lf 936857579513495600) (lf 1335429)) (node (lf 12550840499) (lf 123158187999296) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 134702925594662) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 675621310516346900) (lf 2007277) (lf 2007277))) (node (node (lf 14027071633) (lf 900814488306286620) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 1103500669249847366) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 8781541973183208931348) (lf 3277079) (lf 3277079))) (node (node (lf 50031738707987) (lf 123156845821996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613893) (lf 134704670638088) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 87963346403336) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342661) (lf 972859989193064470) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 9150449851752004452406) (lf 12013887651) (lf 12013887651)) (node (lf 1486246156383641666) (lf 137998776385558) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 16175177937) (lf 118753564753928) (lf 16175177937) (lf 16175177937)) (node (lf 3539321) (lf 108856349163556) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 126454038577180) (lf 7969903271426765963326) (lf 4630585349)) (node (lf 1499191) (lf 1144019866924957760) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068102) (lf 134701583302698) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067257) (lf 7969687075554907602964) (lf 17249067257) (lf 17249067257))) (node (node (lf 14161207443) (lf 900819985864507420) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405487) (lf 1026940568922259546) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345441489) (lf 134704670687320) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309861) (lf 720658406167543830) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 1080958476085968940) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 1130496974353940492) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040049) (lf 111055640756232) (lf 2040049) (lf 2040049)) (node (lf 3342673) (lf 909811792090628122) (lf 3342673) (lf 3342673))) (node (node (lf 58827831877675) (lf 8486466144289054965814) (lf 58827831877675) (lf 58827831877675)) (node (lf 129756332376204) (lf 1103496268250480666) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603)) (node (lf 1245319) (lf 972888576092618788) (lf 1245319) (lf 1245319)))) (node (node (node (lf 17717329929) (lf 1144014371111813174) (lf 936857580453101638) (lf 17717329929)) (node (lf 2039991) (lf 8855464086054305038408) (lf 2039991) (lf 2039991)) (node (lf 119311441666201) (lf 134703462531120) (lf 119311441666201) (lf 119311441666201)) (node (lf 3252619) (lf 936830091722522644) (lf 3252619) (lf 3252619))) (node (node (lf 47832447049751) (lf 15033171996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588751483038) (lf 1117024657037197418) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181459523) (lf 76972122275848) (lf 7181459523) (lf 7181459523)) (node (lf 3244337) (lf 891795194289373206) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 134700106809364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 909820588183601160) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 891800691847495712) (lf 3457381) (lf 3457381))) (node (node (lf 26941055131685) (lf 109963645616186) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1130512368859136032) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 7969687071156861091852) (lf 8523800679) (lf 8523800679)) (node (lf 94567060553772) (lf 936857579513495590) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 1187975) (lf 1245290) (lf 1187975) (lf 1187975)) (node (lf 103916399583387) (lf 125358956118106) (lf 103916399583387) (lf 103916399583387)) (node (lf 137453651968154) (lf 1130517868430622782) (lf 137453651968154) (lf 137453651968154)) (node (lf 3178765) (lf 909808493555744788) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 9371765739143089799212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 16441982984) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 82465788182536) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162431) (lf 7305793441184017317910) (lf 3162431) (lf 3162431))) (node (node (lf 1297089473536073756) (lf 9371954894725486215220) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 12101460473106039078920) (lf 1130491477466808342) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 140203907735727) (lf 936856480001851400) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375473) (lf 7674728328156437577760) (lf 3375473) (lf 3375473))) (node (node (lf 16040583343) (lf 9371927876426256826426) (lf 16040583343) (lf 16040583343)) (node (lf 16174948559) (lf 134703328296996) (lf 16174948559) (lf 16174948559)) (node (lf 206716307161176) (lf 891789696731316236) (lf 206716307161176) (lf 206716307161176)) (node (lf 13422878792) (lf 7453367404769078444074) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 1335431) (lf 1144034161448697946) (lf 972888576092618800) (lf 1335431)) (node (lf 12282388643) (lf 131954281152576) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 134703462531110) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2089087) (lf 7305586274501646270484) (lf 2089087) (lf 2089087))) (node (node (lf 1812111379) (lf 94565113888796) (lf 1812111379) (lf 1812111379)) (node (lf 35738356211743) (lf 139653412798566) (lf 35738356211743) (lf 35738356211743)) (node (lf 105785658223678075989245982) (lf 1130534361642156102) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195163) (lf 8781559987581718446100) (lf 3195163) (lf 3195163))) (node (node (lf 10404369013426501148690) (lf 131952938975276) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11953940559313576148996) (lf 134706147213320) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892581) (lf 855771894291628040) (lf 1892581) (lf 1892581)) (node (lf 3293511) (lf 7010483408616565243930) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275619) (lf 9150485880549023481910) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698504387) (lf 134700509462554) (lf 14698504387) (lf 14698504387)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899)) (node (lf 3359103) (lf 909831583300042788) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 981879286968041516) (lf 972881979425620030) (lf 2483200005)) (node (lf 65424633159703) (lf 119860189937736) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 1103490771766001706) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17249018097) (lf 720657307461222420) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220629) (lf 1144014369366392860) (lf 1220629) (lf 1220629)) (node (lf 140200686117039) (lf 1080983764853407834) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589619408) (lf 666609712007053320) (lf 140752589619408) (lf 140752589619408)) (node (lf 3260711) (lf 7305631311597431685142) (lf 3260711) (lf 3260711))) (node (node (lf 2214830101) (lf 100067638165556) (lf 2214830101) (lf 2214830101)) (node (lf 12027664488512367419458) (lf 1103489670241091596) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61030076604459) (lf 3221536776) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178845) (lf 855768597904474138) (lf 3178845) (lf 3178845))) (node (node (lf 1342130966965354539) (lf 9371927874227233570870) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795)) (node (lf 131951596986480) (lf 909820588183601190) (lf 131951596986480) (lf 131951596986480)))) (node (node (node (lf 1663115) (lf 102264782798906) (lf 972888576495386698) (lf 1663115)) (node (lf 2039989) (lf 1080973869248757832) (lf 2039989) (lf 2039989)) (node (lf 1008925627905540248) (lf 138002668585008) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326211) (lf 882786895388786708) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044239291965458) (lf 16107044892) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35738356162593) (lf 134699569741832) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 81366276538376) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 82469680627734) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 9371846808334429126708) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 137998641790996) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574823) (lf 108856349163528) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424615) (lf 891800691847512096) (lf 3424615) (lf 3424615))) (node (node (lf 1351104630041640972) (lf 125356808634426) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1071971074416656582) (lf 1130517866417356832) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647)) (node (lf 963869285364187188) (lf 936859778536783910) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 1302667) (lf 981902376712224854) (lf 1302667) (lf 1302667)) (node (lf 102816351084699) (lf 136354072559706) (lf 102816351084699) (lf 102816351084699)) (node (lf 794653) (lf 1103490773510832196) (lf 794653) (lf 794653)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383))) (node (node (lf 10805780631) (lf 8043618180232095678508) (lf 10805780631) (lf 10805780631)) (node (lf 6644359235) (lf 16442064904) (lf 6644359235) (lf 6644359235)) (node (lf 65428391780391) (lf 891795194289242120) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 882787996645490710) (lf 3309887) (lf 3309887))) (node (node (lf 123705863905425) (lf 102266795671606) (lf 123705863905425) (lf 123705863905425)) (node (lf 119311039013063) (lf 137998775926806) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144046262788341934) (lf 909835981346619400) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3482023) (lf 7969885240535582031904) (lf 3482023) (lf 3482023))) (node (node (lf 1369155863667154988) (lf 9371981919621785370682) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14027399313) (lf 134703730999332) (lf 14027399313) (lf 14027399313)) (node (lf 2040055) (lf 7969849200743446724620) (lf 2040055) (lf 2040055)) (node (lf 14362402902) (lf 7674755355251759988778) (lf 14362402902) (lf 14362402902)))))) (node (node (node (node (node (lf 286739) (lf 15436144742) (lf 891817184522125360) (lf 286739)) (node (lf 3691421747) (lf 109964048269376) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906933904) (lf 16442441764) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056379) (lf 7674737324360576057356) (lf 2056379) (lf 2056379))) (node (node (lf 1695879) (lf 123155503726688) (lf 1695879) (lf 1695879)) (node (lf 9224227823600260169882) (lf 131956428636256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 138001863393348) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326223) (lf 7674728321559367811092) (lf 3326223) (lf 3326223))) (node (node (lf 14563942553) (lf 7379562415175108132908) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 138001863180296) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 1071939182068416520) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473729) (lf 891795195900248086) (lf 3473729) (lf 3473729))) (node (node (lf 1008911880453079184) (lf 9150422830154240180278) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14564335817) (lf 1103489670912180246) (lf 14564335817) (lf 14564335817)) (node (lf 1974385) (lf 936859778536783880) (lf 1974385) (lf 1974385)) (node (lf 3252619) (lf 972865486751203360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 139647305891946) (lf 7453367415764194721854) (lf 1597587)) (node (lf 1482805) (lf 9371954901322555981888) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 138002668584998) (lf 47834326425623) (lf 47834326425623)) (node (lf 141304358887615) (lf 693635709025861652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3422773267) (lf 864790088797028380) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705567) (lf 139654083887216) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 138002266046538) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 5903651740395191353366) (lf 3211553) (lf 3211553))) (node (node (lf 981871590588432522) (lf 9371927868729675431980) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13490495621) (lf 1130488178260787212) (lf 13490495621) (lf 13490495621)) (node (lf 2040039) (lf 972865486348091400) (lf 2040039) (lf 2040039)) (node (lf 3244363) (lf 891797393312612378) (lf 3244363) (lf 3244363))) (node (node (lf 10773348927598900822020) (lf 125356540198966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624713357) (lf 137999044444186) (lf 13624713357) (lf 13624713357)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437)) (node (lf 3539327) (lf 972885277557686308) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221666949) (lf 819754098428919860) (lf 7969930296323065118788) (lf 13221666949)) (node (lf 12819292311) (lf 131954818023496) (lf 12819292311) (lf 12819292311)) (node (lf 66526426882121) (lf 1130522265135022122) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248821441) (lf 7674566191972782178324) (lf 17248821441) (lf 17248821441))) (node (node (lf 810731505810817156) (lf 12885426204) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 140200551866543) (lf 8855473108646722584676) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859683) (lf 765688905285599240) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 882787994900398102) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 7379535397975390371892) (lf 2214846487) (lf 2214846487)) (node (lf 118210990497987) (lf 1103496267310956556) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630361895557480490) (lf 114354578309128) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342687) (lf 7969903251635556663322) (lf 3342687) (lf 3342687))) (node (node (lf 102816082649251) (lf 9372062982216054931510) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989323) (lf 1130496975696117792) (lf 6375989323) (lf 6375989323)) (node (lf 2007269) (lf 675616916227932172) (lf 2007269) (lf 2007269)) (node (lf 1138716) (lf 909831583300042790) (lf 1138716) (lf 1138716)))) (node (node (node (lf 147337511141389) (lf 1144019868669952064) (lf 147337511141389) (lf 147337511141389)) (node (lf 1531963) (lf 125358687682646) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 138004682096688) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 1071938082556919828) (lf 3383707) (lf 3383707))) (node (node (lf 118209782161559) (lf 6862999537914772619308) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953575613) (lf 137998775795720) (lf 12953575613) (lf 12953575613)) (node (lf 195719848542276) (lf 909808493555515400) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424567) (lf 909809593067372566) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1130512368053829652) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 882809985133166600) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 7453250305681208459296) (lf 3457387) (lf 3457387))) (node (node (lf 129754989961386) (lf 139650460008506) (lf 129754989961386) (lf 129754989961386)) (node (lf 62128917192777) (lf 16441983012) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783959) (lf 8781370831999322030092) (lf 17114783959) (lf 17114783959)) (node (lf 102263641948218) (lf 114355518177318) (lf 102263641948218) (lf 102263641948218))))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 909834881834975280) (lf 1106053)) (node (lf 3959873587) (lf 9371846814931498893376) (lf 3959873587) (lf 3959873587)) (node (lf 5839151123) (lf 138000118136870) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 972854491634925580) (lf 2105589) (lf 2105589))) (node (node (lf 7600842271574581133446) (lf 819749693805658140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953559213) (lf 15301689444) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 1130514570432561222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 7674737328758622568468) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 9371846803936382615596) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235342531) (lf 138002265882632) (lf 15235342531) (lf 15235342531)) (node (lf 16040911047) (lf 909811792090447880) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 8781559988681230073878) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 8043645207327418089526) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130514567211335702) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723467824) (lf 972891874627551240) (lf 202317723467824) (lf 202317723467824)) (node (lf 3449251) (lf 130849265991716) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 1245212) (lf 7969885257028256448574) (lf 872488965)) (node (lf 169328347742228) (lf 8855473088855513284672) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804250415303) (lf 16845094950) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619838) (lf 7305604288900155785236) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14161191059) (lf 1144013269854748700) (lf 14161191059) (lf 14161191059)) (node (lf 11732696719620923899934) (lf 9371981935014948159574) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6510223393) (lf 134704133816400) (lf 6510223393) (lf 6510223393)) (node (lf 3195173) (lf 7674539171474529533974) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 1035922479409578028) (lf 18143888236565) (lf 18143888236565)) (node (lf 56629748359235) (lf 137998104821772) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974501) (lf 104457765683208) (lf 1974501) (lf 1974501)) (node (lf 3178833) (lf 7305676349792728727578) (lf 3178833) (lf 3178833))) (node (node (lf 161635054829607) (lf 136351656640566) (lf 161635054829607) (lf 161635054829607)) (node (lf 15906513037) (lf 1103490770692259866) (lf 15906513037) (lf 15906513037)) (node (lf 2056439) (lf 7674512144379207122956) (lf 2056439) (lf 2056439)) (node (lf 100065759780918) (lf 972886377069330468) (lf 100065759780918) (lf 100065759780918)))) (node (node (node (lf 17716813828) (lf 864791194214334518) (lf 7969903275824812474438) (lf 17716813828)) (node (lf 1581239) (lf 9150566955237920948296) (lf 1581239) (lf 1581239)) (node (lf 123709622509769) (lf 138001460478000) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195139) (lf 882786895388770324) (lf 3195139) (lf 3195139))) (node (node (lf 98966046916740) (lf 109958276907036) (lf 98966046916740) (lf 98966046916740)) (node (lf 7084410014100092207262) (lf 1144040757645885542) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 909804095508938760) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 972859988789985302) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 7379562419573154644020) (lf 4228112411) (lf 4228112411)) (node (lf 127008023109831) (lf 1103512759985618956) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 93461709930504) (lf 1941733) (lf 1941733)) (node (lf 3375461) (lf 765699900402073632) (lf 3375461) (lf 3375461))) (node (node (lf 837764100167843978) (lf 864793390150582330) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 1103489671583268896) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7231817308207136849932) (lf 8121147495) (lf 8121147495)) (node (lf 11543830572) (lf 972885277557686310) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 647199) (lf 15033630816) (lf 647199) (lf 647199)) (node (lf 1414164371814563866) (lf 136353804124246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909840411) (lf 1130512370872401982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7969759133148945661972) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 6863008545114027376684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1153027620231151776) (lf 137999446966280) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906676933) (lf 1071938082556772360) (lf 15906676933) (lf 15906676933)) (node (lf 3440955) (lf 7453340372176197894166) (lf 3440955) (lf 3440955))) (node (node (lf 1297071879269629980) (lf 139650057355316) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584177088541540430) (lf 972881979022753800) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3260783) (lf 7305766425083811184672) (lf 3260783) (lf 3260783))) (node (node (lf 129754989961356) (lf 8486484160886587736122) (lf 129754989961356) (lf 129754989961356)) (node (lf 12396716473473078771784) (lf 16844718116) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577650871) (lf 909804095509151756) (lf 16577650871) (lf 16577650871)) (node (lf 963875882433953856) (lf 909820588183650346) (lf 963875882433953856) (lf 963875882433953856))))) (node (node (node (node (lf 1597573) (lf 1080981567373705302) (lf 972886377069330480) (lf 1597573)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 138001460477990) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 6272568606372032331796) (lf 2007229) (lf 2007229))) (node (node (lf 114359947894924) (lf 11543085084) (lf 114359947894924) (lf 114359947894924)) (node (lf 35738356244535) (lf 15435907174) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664186910) (lf 134703462727750) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845128286226) (lf 125355869110316) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 55530236715075) (lf 138003205521416) (lf 55530236715075) (lf 55530236715075)) (node (lf 1108016365720846534) (lf 87963480621064) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162439) (lf 8781623039076013375510) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 109963377180726) (lf 15235113123) (lf 15235113123)) (node (lf 1486246157188972619) (lf 1130534358420930582) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 17248952529) (lf 1071975465952673800) (lf 17248952529) (lf 17248952529)) (node (lf 3187075) (lf 111055640854564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 10201415708) (lf 909831584642318398) (lf 1409392645)) (node (lf 30239992635415) (lf 9372026958916594040896) (lf 30239992635415) (lf 30239992635415)) (node (lf 972895731106496662) (lf 138000118186026) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067249) (lf 693635712783958036) (lf 17249067249) (lf 17249067249))) (node (node (lf 12013756563) (lf 12214255644) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 1035947768177016922) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709622460577) (lf 1103512765085892696) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162407) (lf 720658406972850198) (lf 3162407) (lf 3162407))) (node (node (lf 1946378261) (lf 1144008871808679980) (lf 1946378261) (lf 1946378261)) (node (lf 56630151012419) (lf 134699570036748) (lf 56630151012419) (lf 56630151012419)) (node (lf 1974473) (lf 114354578292744) (lf 1974473) (lf 1974473)) (node (lf 3277139) (lf 972862187813339162) (lf 3277139) (lf 3277139))) (node (node (lf 58827831861283) (lf 9371909859828724056118) (lf 58827831861283) (lf 58827831861283)) (node (lf 129755929673868) (lf 1130517866014703642) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056419) (lf 5903633720499123699724) (lf 2056419) (lf 2056419)) (node (lf 1245323) (lf 111056983244836) (lf 1245323) (lf 1245323)))) (node (node (node (lf 1155211) (lf 864793393237590074) (lf 972886377472131142) (lf 1155211)) (node (lf 16711606425) (lf 1035937872572366920) (lf 16711606425) (lf 16711606425)) (node (lf 123709622395033) (lf 138001997414448) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260675) (lf 81370168983572) (lf 3260675) (lf 3260675))) (node (node (lf 1252030385236402194) (lf 15301640220) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9371810785588483047582) (lf 1144046255204073578) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 675621309442588680) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 909809593067290646) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 864790091615698996) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489772093574) (lf 134700106825748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856929895) (lf 936842186350477320) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539301) (lf 909815090625413152) (lf 3539301) (lf 3539301))) (node (node (lf 26941055131661) (lf 117660227125306) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1103492970118201376) (lf 13893198023) (lf 13893198023)) (node (lf 8523800663) (lf 8781343810401557757964) (lf 8523800663) (lf 8523800663)) (node (lf 94567328989228) (lf 972886377069330470) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1302673) (lf 16107372656) (lf 1302673) (lf 1302673)) (node (lf 105015911276715) (lf 126458467762266) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020317460381850) (lf 1103500668712976446) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 936830091722620948) (lf 3195149) (lf 3195149))) (node (node (lf 88520954929301) (lf 7084387488397454164012) (lf 88520954929301) (lf 88520954929301)) (node (lf 5570601027) (lf 16844636168) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 82465922400264) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211583) (lf 7453367393773962166294) (lf 3211583) (lf 3211583))) (node (node (lf 106113677910169) (lf 1144013269855191092) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455614661) (lf 134700241027094) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452495) (lf 972885277557686280) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408241) (lf 882793494203629600) (lf 3408241) (lf 3408241))) (node (node (lf 130854635823274) (lf 9371954898024021098554) (lf 130854635823274) (lf 130854635823274)) (node (lf 132506252353743) (lf 138001863180324) (lf 132506252353743) (lf 132506252353743)) (node (lf 25233924214) (lf 909804095509233676) (lf 25233924214) (lf 25233924214)) (node (lf 13422911560) (lf 7453376411968333201450) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 1597575) (lf 1117015861950873696) (lf 111056983244848) (lf 1597575)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 138001997414438) (lf 1761367) (lf 1761367)) (node (lf 69826438225983) (lf 7453160227091591118868) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570207763) (lf 1080958476085461020) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956087) (lf 16107044970) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1103496271471706186) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 7969930269934786052116) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 136350985551916) (lf 102815008776339) (lf 102815008776339)) (node (lf 1459221259480481796) (lf 138004682096648) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712081639) (lf 882793492458504200) (lf 16712081639) (lf 16712081639)) (node (lf 3342663) (lf 7231844337501482516506) (lf 3342663) (lf 3342663))) (node (node (lf 29140078338053) (lf 9371846809433940754486) (lf 29140078338053) (lf 29140078338053)) (node (lf 981897982089117834) (lf 137999044345882) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811091) (lf 666609713080860684) (lf 811091) (lf 811091)) (node (lf 3383707) (lf 972881979022753828) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 1026915283241828396) (lf 7453376426261984362564) (lf 4630683653)) (node (lf 11437512784544503578662) (lf 123158724870216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 1130512369530224682) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249018081) (lf 7010483405318030360596) (lf 17249018081) (lf 17249018081))) (node (node (lf 29139004465171) (lf 864793387331960860) (lf 29139004465171) (lf 29139004465171)) (node (lf 140200686117023) (lf 1117012562409242714) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709555343520) (lf 675616911396012040) (lf 123709555343520) (lf 123709555343520)) (node (lf 3309863) (lf 7453205264187376533526) (lf 3309863) (lf 3309863))) (node (node (lf 2214830093) (lf 8043600170231632674868) (lf 2214830093) (lf 2214830093)) (node (lf 12027736546106405347394) (lf 1103490769752735756) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 58830516477995) (lf 104457765699592) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342685) (lf 7305793443383040573466) (lf 3342685) (lf 3342685))) (node (node (lf 1342130966965346338) (lf 1008906379203444790) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5436465223) (lf 134700912115744) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7305586270103599759372) (lf 1859763) (lf 1859763)) (node (lf 136349643497592) (lf 108856349163558) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 1155085) (lf 1144016570135068730) (lf 8781623067663315697738) (lf 1155085)) (node (lf 1581209) (lf 1144024264971468872) (lf 1581209) (lf 1581209)) (node (lf 1117012018962432152) (lf 134704670638128) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3350935) (lf 891794094777745428) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834835) (lf 16643981340) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028272) (lf 137998104625160) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 81366410756104) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 7453250300183650320406) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 117659824472116) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 1103486372243030036) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856897103) (lf 111055640854536) (lf 62129856897103) (lf 62129856897103)) (node (lf 3457383) (lf 909815090625429536) (lf 3457383) (lf 3457383))) (node (node (lf 1351106279510409228) (lf 126456320278586) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 1103500666699710496) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 7305631306099873546252) (lf 7986667575) (lf 7986667575)) (node (lf 1116991672695062580) (lf 972888576092618790) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1433739) (lf 1008923974476496982) (lf 1433739) (lf 1433739)) (node (lf 9224227824150620029098) (lf 139652607492186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191321466421276) (lf 1103492972534120516) (lf 191321466421276) (lf 191321466421276)) (node (lf 3211535) (lf 7674701299961603538964) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394327) (lf 8486340038001930223660) (lf 119307817394327) (lf 119307817394327)) (node (lf 5570650179) (lf 16844718088) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 909809593067159560) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8781532967083465801750) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 7896044233139708969014) (lf 123708011454617) (lf 123708011454617)) (node (lf 14027399367) (lf 1130496975025029142) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317645164718) (lf 936857579513495560) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 3359091) (lf 891800693458386976) (lf 3359091) (lf 3359091))) (node (node (lf 167133284016172) (lf 1080966172667363386) (lf 167133284016172) (lf 167133284016172)) (node (lf 16175079633) (lf 138002265882660) (lf 16175079633) (lf 16175079633)) (node (lf 2105593) (lf 8781505939988143390732) (lf 2105593) (lf 2105593)) (node (lf 14630871130) (lf 7969903260431649685546) (lf 14630871130) (lf 14630871130)))))))
set_option maxRecDepth 524288 in
private def p34176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac0b5912696572ccc5938b2b22ae051487a517187fe24c2499c3cf079a3262498c603125e24cc2ac8930988f058c872883d22de303c61f8afb079a45c459a802f0e2e0d941b38c43188e461404a9182a30b2cd45d19181178d460e0b180ff096e06128c0c145026245fe038806322fb19f43cb8674a2e345bc57d8c3f22e20d941b08c43075a30ea8bdc1db03fd27e6303860313fa15644fc4717805e196c02981ad0cd2002c3268717067d45e61e483cd191d45de32a811322e544de38f865f80e2197c343465b8d6e1afc326865b0cd21c7489b5171a2de16bc2db851702c6439441e8935181e30fc57d83cd22e20e9462082f9067e1c5c38e864d0cb619a435f805322eb000c0d651738d0201c28b8c60b0c1216644fd516f82c6181c301916d83e245ae12382d893f7181c3028ba3187e310c57d83cd0b122ae44fd811322d301c433e86810c9a19543348719226f44dc02951678f0e1c628b2c6bf0e8a1c728b1c607159627ec0da81fea2c306b48afc18b03a1456e8798be2a2af06440d6515385d6060a8a8c1b513f544d617c8429068924d641e9157126a050c8a84935982620f48af8c37220202140469135126a456a89ac19122ae181430190e5174e44d40d684f309fe315c855915318b201c429e867f0ca21c94631846f15820e642ae82f1157a14dc1a95135a1ca2e9c8ab91350d7544063038603220144d632a8681226a01c28afc6070c0607c4880d10105a9457627f833ea2b7455c8a851598c0e06ac874818b186e07c40e851578c0a0f241e6915598b242ac62b5153a1ca2e9c89ac15118c5439602c90e492730be41ca4935a1de44d2498c603126224d42b18938a2a32fbc86e8afea29f42ac64c514d976242ac5d9514b809e000406b4201840201c28a4c06103f6451e33b91458f321b4a8a1c3d1011d44f68a08070946f44f40384a318f0e1a4a517c603146e28c42b18a2ea2831a4c89fc7870d0144f6341909d01ad080634282012277196c36c5139829a05445ca5137800a0cfa898d1312266075489acba7029a2e0a899cba3029a2dfa898cb79029a2e7a897c05721a544b63928394a2571e5c34750dd80664366027807121ba19a2606c7710d412fde5fb8af306c22fea41ecc0d1866063441e81d30c1a182c303860321b2050c63381e703e20b6416a9129846a0b6c89150d998ce3034619818d107a074c86c91278c0e180c03890e30d020b6c32a82d10d7608d40d5489991321ada892c14d01ad448e0fd90a7035544863cb86b6a23f1e6434e511d8c1a182c0f7511b8f2e1c5a88cc3bf02a201c433e86810c9a1954397871907d2120419e51178f3219fa88ac11922271a7432891118cfe01c2394c6a10ee21ca287dd0fb0d09435686a813100ae2d42887c6070c06057417582d4a21b0284038867d0cfe1a0432686510caa1a9434e869302e2046424080d8a217058483a483d907a43c46258c6703aa3032884c0ab01d9441e34a87710d79441606b804f21d71a3c44cc7970cd121163cc8688907b180c30288451132181c16882531079226616d90eb11312116875884505b6226686d8c66908b181c44c860305a2094c42251038f3e1dfa878c60721af016c87848999976226486b846f21de2ef2880c24f05b143fe34b90fd832243ee0d590f98cb61afa86bc8990c0e1814655805d08ce435a44cc6050b7216bc03b807d02c605840ae8cbb177a2f94245846f21aa32ac855843f113143de3d087638f361d8a87ac6bf00e2196c34250e58c0e181487250f183e20732875d0eb17ca43c45de814d172e43ce3038603048e0bac16850f1828643be303860521db016409450eb8286181c3028145028e2ef45cb805921c943a60c881aaa1cf181c3028128a1cb02c409650e383f6438603890df8da243763cb867ca1b707ec368864d0cfa01c486cd0d11975435e0948bbca1ab04bc0988b6f16a2434e021806ca1a318141e583c70ef732748558caa8cc7198c3bd50cf8b9a199c31150758c0e1814374c05902590b4e2e6907485a30b4c04482d08ccb199437450bfa17e1baa333c6670f3943362e785f4a197173431250bba1761baa864c22d218f1e2c36ec79b0db9199e33387890bf143162e685f8a187176431247018cce1c0417046e585c2090438086df8f3e1b92330c6df05c2198438250c18f3a42fe3cf86daa17b081c11647838f06168a85dc79f0f1142e633086e7048142de3c786dea16b065c0f981caa16707c40e450b18636003438787970c9542be310858b0f3a1e7c3ba4e039c06076c80850ad85720a02855c05d07ae0c2c1cf50a98156031a853c6b70f2e1b42142c607051a0a12852c60705091bd63cb86f4a147180c31d90a1851e186a84fc07b0116061284ec7710d29426e02683d70a230d4c28585110b8510de2f58437009a0f5c1a95099809a0f5c1a850978c02041c2305095815e1072849c5b10b7a10e23a0c7970e81424603a908f8106061a500c6030c0e2802846c3e921171c5c844c7970e5d10f621e85b3086d421e25d861aa10b2c3c2378b1aa1070f4c026837706060d4a840c1f3039941fe2fb84e920fb1e2c3a8c79b0ea141ee2dc85ab20f3154c30d50778b9a145c2aa90758bee188c839c78920e31e7c3ce506f950e1114536506d8ba617e2835c5f90b3a08aa834c1f90b1d419e107829704d5) (ReplayFast.packedGroup 6 0x2fa40ea84f7125d13f6302883d126a1db4303860317820b4411a816b155643cc85581b3032243a435c86510d8a06ec0ea8a2f02ba2fec87783cd226213f2879cc23032243a435c86510d8a43cc0dd4aab907a181c301911d15563104611805b03e207340e882d503a6062c0a191029557181c30182d1046a20f430285b70b5e01748558517155602340f8839f181e30fc01383cd09fe442c0d7913321e92aae30290ab00ba181c30185b90b5e0b54045839f087e00a40e88aab181d447630386050c062e3c5bf805d03e2074416a802901160e7a5e0c76d02d6181c3028603178244745c78b7f00ba45da88ecbc10eda05ac49a883d0c0e181430185b70b5e447402e90ab0a2e45b4607917783e20744014839f049e022c16c516d8c0a42ac4bb824f22da07c461f84ff111145b630290ab00ba181c30185b90b5e0b64045839f087e00a40e88aab987e312427f8429155544763038c411846016c0f881cd03a2443c0e9818b17b2051c881d127079e329a5e0c2eb145d2ad630290ab220528be3b6816b107a18145178c2316fa2f14855889b079a307a517c9350eda05ac41e8605156a07545bc8bff178242ac0a38bfb079a13f23b6c83d223a14f48b6876d079224d427e8143029a2ad40ea90ef173d28b63018a2d145e157451a49778c0e180c12f825305a113f60c886070c06449c03881d50cfa1a0432686550da21aec8ab90e909fa08d411b82d105b6098412c82030aba25dc56c822b22e3431c2fb511da2da20f41e4911d21e245c45e38afb028e43745f551718c0e180c0ae910f05d601e41688253030545be0b090eea23b183430581e7223a015c0e9916d0eda20f41e489350c0e07c40e8910f004a062c8859127028e05345cd516d8eda20f41e4816b126a181c8b68b7f00b607c40e681d1221e074c012818b16ea442c5b88145224d45b6306860b0c0606cc29e819116f2079c0ea8933037624dc2ae91518d8a45140ff514783aa2cba870c031009d1db641e893502d61db4607853d0c1a182c303860321c22f1417582d104a6079c5f481d51081432686485f6a1c320f40b58b7d0792226e0a38af721ba2fa23b6cb7d0792181c02d81f103a200948858be91742053486e8af682d7181c301816322da05aa0fecc2309fe323a0b5c16b02c6439441e89350c161824302876d03fa2b2c44d8c232156307c1e684f70aae158c8708599074a0e845998c1b03ae00ec89fc1ff228e019233bc7990ced438630386050c062b0c50181b5022627e687081fe89ef24d441e89f9126a44b40ff86d10c9a13da896c1d517d127e630185890aba309c1d2911d1666075c49b489b907a058c872816b03fa2b2c3b689350c0a27e4855889b21e707545ff49f9907a13fc0c889350c0e180c64790f3124e27e2881cc93074a2d02493c83d126a181c30286030aca155c2b1912d074a44744939103120944b649a860b0c12181c30286030b322b0c50191038226449a879c83d09fe24d40ea8bfa988f08d48744acb8c0a2e845d984ff21562ec20fec76d02c6439449a883d0a7a07f45d08ab5157f07545cf4ab58322181c30189f983761b0c362864d0ca21b4435c90e9046a0b4416d81fa83fb20f43b681fd0a7a27e461744f78d8606ec0c78be883fb20f43b6853d02d624d414a84f7159607f40ea846d0c0a180c560855d157a14d42978abf156a13a48658b2ba0e21d3a0fec1910a7a183430586070c0606ec36186c50c9a194436886b921d208d416882db03fa15740f38936959f168c881874e959720f43b6853d13f311bc3028a788edb058c872816b107a24d430386050c06303c5d184ff187e42ac6208c490792054423780710cfa19fc340864d0ca2195436887250d761db40d5823505a20b6c10189398aba155c560476d8c0a13fc61f90ab18820f24492416b82c6439441e860502d642ac3b6916f181e31245d18c41079e3124237815100e219fc34086510caa1c9435d81ad124b002c1c9476d82c605ac872883d126a1db444d853d12662e844928c2e926706448ab893183761ae4495c7990d89249641e893502d6058c3b6889b0a7a06cc306860b0c0a11bc0f389249137058c30290ab21ca2ecc6118ca702a206441e791268edb181485590e503aa075c3b6858911362ecc6118ca702a2455c1e790f4924744fc35d489b879214f444d89230caa1aec8ab8be892471a040388151173d226e5a68c2f1962455c1d686b9190e194417a912c8edb439444d83c90a7a15ac3b686550d76248c8ab8c2e92471814495852312462ada495c605157a248e8ab846f1741226e0ea860521562ffa2b0c0570923024c036416b82c6439441e89350c1618242db85af0a2e311c0b5889b03aa12444918599074a158429e8bfe8ac345e43028ab70ad61db432a86bb22ae2e842368c2289231814301858913f206d45678ab7125615841d2893100e2044c2488bba926319fc34086510caa1c9435d9157183e24e4611492b984e324c5db9157079a45dc35d49238c0e4544565489b8c1a182c62381b303ce226a47fc5591575226e0b58c470b5e16dc28b816321ca20f430586090c0e181449188ff125e24c429e8599074a2ecc088889a82d7311c2d785b70a2e058c872883d126a182c30486070c0a447487989331656075c49188ff125e24c444d81b70b3204448b88ba11736)) (q (ReplayFast.packedGroup 6 0x181c1528239126e20942b447e7a1e62ea4108860d0c16181c48087e7130a08e42b4cb7101da00940e881e6853343cc5d482110c1a182c30389930ad22e6c14c8a011202273c14f898504a607bc0488182853315a45cd899321e6288c0258ba1174e2ea410887e9046a180c3f8829b0532209c51986bf0d6e1d143cb86850da207fc2c380710c060eec0478581012a2ef41e18bb69467181c51947f18c0e1fc40fd86d50f0e1aec519d0e90356457c5d14569a1e62e845d38ba90422180c303814905ba273c51a81fb21c60a9436a83bb0f0e1aec0d791310ad22ef24c9d0f31446264c0ad8b9a94472e845d485bb0b5e181c5b8824b04721fa44c2499382862e9c8798ba90422181430182dd144628d4871848f177523ce35d81aa90a724dc15288f28fd3180c3f48297054a28d23f4c603138a0a6c4c942a7853e2612108c211140216ec2d78607054e214c87287e9189e28cc55f89ce9467183430491868fd3181c3f4860d0c0a1824519918d139d2b5e863822a9467439450085bb0b5e181c5198abf853e092c4c24a3383a6250c445cc39110707545f94853974e084430387e903a6214c03c8b9f03aa076c5d18b27039e0054036485d8406161c2bd48538c0e08443f481d3039a2afc5d1484b8b0e15f2153c60712ee2172137c5d7090a1892108c26f22f20a9c10886eb0f3e1b6c3028603220225dc0a1816117762bac445885311060934247884b21ba270a137c26f189e0a9c1378ba921ca2e140e9894318720844375879f0db607548c28b6101362e4c4e1c20904550a9e13782a7046a270c0e9894318722fcc0ea8c4e9287016430389429387180c303917902c20b62153c20f046a09bc10886eb0f3e1b6c0e986030c0e2ea487882d1174625dc12c8ba703aa08ac425426f83a6180c303918b04de08d41528297104e209451a82a71746073c0e6802501122e8411c825f01da2dc2153c603104e074c30390e5054e250e0e781cd004a022483a42a796fe08e4607426f84221bac3cf878904de0a6c4a1426fa3160a540e986030c0e209c13790e517460a9c4abc18b039d250e3018943049e095451a82131465250e30189c5132609844e182138b9a17da108c213052a462c1388211041e082415390e504de0a6c4a18957049a264a153c1d30c0a180c304860b0c0e2e8c02d81cf039a00a404681f3073e2e7c5d08ba7177a2ecc0ed81ab07922c9c35f87450d0a1cac1ca82f5175a0eb45db85990b1201c41538ad6a317462c5cf81d5174d462e14a860d0c0618248c582a5052e461c51a518ba1ca0a54137829b23154636177812982b204a28c5d0e50c1a18248b78993230f4624177516f8b7616bc125426f8b7616bc301824b1389084e136826f0426083c1048b9397262c0c8b78aea97272e4c8c38ba8a313056487750e582be43928c3d183009e19a43cb86b721d2305a8c2c05902571814303812aa3070164302860700622d84095c0ad02552e4e301860722f245bc4a182d50286058c5b88bbb01ae1a3c34a87970ee219a4341807107960f1c1e08b931765250e1278259128545e60fa816aa2ef083c152826ca25f0244897516d8c0607d41ea916b8b2616023cec79f0f3a432a8b1c20904da1bac3cf87890bed451e5d1853d176542168428aeaa267143c2c251318c062fea893c3d5011d447617c800c8cab0f2c1e38654a217180c303816322d5434e03b807d21a5440e3018607220543ce879816aa2070b6412882d4a1e707d4301910101162fee2c285230b012fae025816317d52fde301857d0b0a161c1dd820097d7091c07644fd841213f25e0c7970d85226e44d914716692e4e55a8b79805e013a597c605188242ac61f4b1380b607c430381cd03a2074c0c59126960f2ad40178062958f43a40d784ff187d2aae0388935924643a2493c7870d75226e0ed81d717d52236354876d8f0e19b232acc232156307a0fec071228203720b5c83d0c0e1814301816b0eda07f46118b7d00ba42ac60f83cd111a0b4411a889b178a443c046839f004e442c5d0814d014201c434086550d2603742148c2e91370f3444d488d83fa1db4611883d02d618148558c1f079a2df4175889b178913f611590bf04d913de3cf86ea83fb13dc3b6883d126a18140fe90ab17fe2c3c0c6803309fa22340ff85570c99223636a87178caa19b402744fd83a607548788c4083fb1db40b5883d126a182c30485b70b5e145c27e81fd17fe2fec57983cd09fe1c5c2cc8c030b120d9452c865b0a6614e40d681af158e2b440c9823d20fd1c5e5798bfb074a0e845978bf70e2d07f641e876d031a223458781fd006619360d686b70c9a19a4027488d831a20f449a876d12ee13dc30586090c0a017455584ff0aae158c446859907be0f4455a839f03b6009c493910b15952236301888c955706342d785b70a2e2aac0d64adf860a0ee2555c6b70c9a1b4433a8935145e2aac1d283a115be2c1c0ed803b00c92aae41e89350c1618242cc8b130b1207fc8b181d321e22bea517c6b70c9a19a4497c033009d19460ed806489fb2e3c5bc8ae7171a06341e684ff035a196c1b2836117260e845c444f78eda05ac41e89350c0a2f0455584f716fa2e3c8558b8d16f213fc0ea893289ef24d40b5876d17822aac0d985af0c0e180c16882350c1a182c30285b721e642ac28b84fd03ce) (ReplayFast.packedGroup 6 0x24dc16d817712fe1fa40a1808b0112020c302860313d631d41e080710cfa19fc34087970f321e1c33487250d7606b4279858518f613fc63790ab18e211bc1c982f1000a2ce61a9835b00a527ae5e687e901a62ce40d686bf0e8a1c745ac8c71078e27aa5acc08b00fa1814855839f18de0bc421483cb06892ce60458089010616bc30185b909e6161463d84ff18de0dfc1ab8439149b12dc84b49eb82860a624e9c79b0f031e042d1498f8fd202840a1860503561afc3a286850d2e445c06e497f82ee1a3c04486030c0e443c1688235014225fc5ec83c7028643d48af497f8286022c044807d0c0a181c855839f17aa00a421481d101ba43fc5e3493798f223ce8878be2854f05dc069812b0b7616bc3018607052a08e41259187054e23cc5dd8977126e26224bbc143011602244bb81af0d7e1d1434280710ace44c465d49778116022430184f30ac6161465d47f18fe21afa479c239230e034c095808b011216bc30186070b7225dc479861f0536122c5de897f0b0a143c21f48f38256050c044807d11e6122403886810f0e1aec51948f38c06034c09581430c0a16bc2dc89b7087e42ac5d983c700e207f434080070f0e23ca4bbd1870c061a5414d8937822222f234ac0a10286180c3038989091e122c0fe41778d1e034c095808b011201f430285bb0b5e180c30385b917422f14887824b182e30bc0bb820108de308c855839f183e10fc014842903a2303c134897f053e27aa100c6050c06181c8c38297053e27d20bbcc2f0caa02240a1808b00fa180c3038177186616042c38695181e07340e9820118251b6630286030c0e263c51282a513991a56044808b0c0605dc61985810b0e30bc32a8c13028644b410041778d1e2f146178089221e305c0958ba10c06181c30f8695181e09a44e9817710bd1a5661780890caa050c03e8607039a074c8718c128d1f46345ac868f01160224301816b0b0a1604617816701a616bc30485b922da143c2908c270986307c21f84ab08520d94526468fa3321a3c35486ab0f0e1dc433686bb0d061b5c0278bef005e000c01689768d1f050c0b986d90d1e1a543cb87710cd21b4434186bd009e00b4001802f006a25dc63184ab126d25de0a1808b00ee022403e860303f6080c03881ad03a6161c2af806d0b022d4249bcb3918a60eb462e46d9828605bc0b9919902562e7c050813116da036436a86d912ee1e1c3a28b4d0cda1a14027805500e200d41f08937190d466e08280c6a333181c0958143011201f449786690cda1e5c3c3868f0d521b540b9816f16da2e9c0fd81d303aa07345d14b6d82860284097813101b225dc6318b4d16da07ec0e990d292ef18143018481090a25dc442519784d20aaa8cac76d0da92d66301860705b62d6411a82d123191fa6044807d0c0e062c0c887e8a31b059c069812b02c92d660958143231a2e844c9868f0f2e19a44978be8825704ac617812b16b219548c9c14321b12d66018918516b119563028654a3230b74101518f86c20cfa380c4ab07dd04ae87281610256056408581290c1a18241778701170504ae095918d828644128afc08900fa181c87481ab2297457c5e35105a2961d1435f81ab000e000c882514b8ce21a5c8a5518b879e4342491c923035d461e30286030c0e26f414d8980a3072f648558bd4a2fb01c415791798d0645be3b886fa825704ac085812902b20584872860d0c120bbc8808701a1ca05645ba8161170a0b745ca8b6102860224301860700e2438c33e81d30f2e250c3688b7f040606d42c3870113a52d8630283c707962e3c8558b8c8257058411c9183009e19a43cb867d0d1e058463c81430c0a04ac5b0809b01b2445e2148c6f215631c41e38070825701f40955101989e08e45c150f394621a7a873c00d00e2445c32750898e8a1b2a5f9cbbd04d2312a389c7870e252e4e0558bea8e3f1bfc38f4b278e8a1a8a55fd17d00e1288e03883ef211219f2500cc3704d2313a4e7c7d705c92716446816e937f1db433c49938142035a49bc3ad196124c63d086ed8f361bb2480c14702de035c51886a890a71dc436448278376209603086cb0fe31d1433d47d78ad21c1232fc65f0e691e363a286588e034394301808b0b022e5430f8b968dd71c0437545698f1e1e3214cc68500e10846104822c82531814303821121e61f5c14c90e50ad22e140948bcd028e2094044808b18f21fc461c81d100520e7c5f98c71078e437458147f18c061fc463d858509e624cc60b47f1879e1fc2412c7d721cd1fc6038867f0f321b140dd8191182d04a63eb86050c0e04a23f4c1d1187115a6872860d0c1215a48b79187104d15a62dd85af04960a9e16d86070fd20a9c5004299842243cc5d48569104a1834305829903cd1f9e3f886c2853343cc5d482990c0607cc5de87e71545209e30388268ad30a648798ba9042208d45d0824f0ad207cc5de86031202214c3f38a3492032ef43f38a0090a7180c14d8aa28ad32e8c241c191126243a214cd0f3175218343048ba1053215a4177824f0905209e3f489ce904b180c3038853120115a610887d705320b6c127825f0ad11f5e306860b00b6015c0f587d689071814301815b02f62dc45dd8239138a26ec24189be8ad32e9c108856914661adc3f8c7970da207ea3f3c61f177515a63f390f31752084430686030c16))) (q (q (ReplayFast.packedGroup 6 0x31c25b6cb2f08de31225b0c07116b319f43cb8b418cd2014a59cc11708f60472599c129228e2ef2583c53d073128b601a836100a528961cf8c40944712ac51149fd8f2e23de39783ea872309a4004800b023a0e440df46fb8cfa01c232ac3a518e105de16e826911ed05964c480708237050c04580890c0605940b1815b023616042c38177178a305c617865500e219f43cb86d12322304a0bbc089023605940ad807d0c0e05dc37d8be318c60b745b6818b0322074462449eb9746263e0c8868e92ef18141e383cb22991bee04580890c06046c2c284f302ca056c0a186050df625dc34783c70796460a4bbc08900fa181c0c5819113d51bee0bb808b0c06022408d85810b0e050c4bb86fb00e20b744c4d0df040525de04580890c06161403e8607078e0f2c3f482dd16da062c0c881d1165d1fa62878c568df705940ad8bcb0286197c04586030112046c2c085870b0a143c2c98c5718ba12ac1b283ee82ef022c044860302361614279816502c6050c3f48c790d1e04ae30283c7079631c48558c6e823705940ad81630256050c045808900fa183430286090c0e05dc6198bbd17ca31ec65d90d100e21a043c386bb0236312c0e8802903160e7c655846f035608d410082ef0db1046e0958bbd02864344038867f0f321b1434e808b00ee01f43028269032206e40e990d5022e046c004800108de32ac855839f193a0c148c08c8b16a20d841d29119196505de0b28163025618140bb8c2f18f22eec37d8c4904d225dc1e483cd12ff453c65349778df631240c88143011601f430280710cfe1a043cc87870d8a1c640df853d194e42ac1cf8c9905e20c1427f918f190d1bee0a1808b0112020c03e86050c0e0744014818b073e3024653803307921a3c03884f309fe19f464c879712ed05de0b2815b02c6050c30686050c0618241e782ef02ee25fc03886810f0e1c6437d8989178a305c6118c130c3e263a4dcc2dd144926264c486090c1a058c0ad82ef011201f430286030c0e062c0c687e903a22fbc30f8bc71882263e16e846f144926261e7814300e21a0c3b887430d021e1c35d867d0f2e1b44304860d02c6056c177868f035613fc11a89b90c3e26244c78bd908de08024dcc4f3079e050c0458089010601f43038c7118de30e4627846f03a2073401481d306b207fc20f855d0939262630f898f05ba2624100498f879e18143018a25145a26262378c5892ff1824306816502c6056c17783cf0256050c044807d0c0e2e845d48b9b174e2e8c16e81d1031628b20bbc6090c1a05940b1815b05de0f3c095814302ee2e845d48b9b174e064416e8a2c92ef19a459c46fb8116022403e86050c0e0e2c1cf802905e20c140e88c3b181e25dc5974177879e050c03886810f0e1aec38c867f0f321c9434e867d0f2e19d40b2815b02c6022c03e86050b6e16bc0bb90ab073e145c17886fb060a0f7c1d2897f131226145a08131160d262660d8b33006a04c4031498589fe455a4bfcbc517aa2f444bbc4ff231d1bee03e808b0c0a05940b1815b079e050c038867f0f321a743928177073e0bc485586810f0e1c6437d8bc517ba2f541b2915c8df705940ad8609098618140b183cf028601c433f87990d3a1c9434187710df605dc855867d0f2e1cbc33a86030c0e25dc30f8269055a27f44fb816d09562c1c27f8c2692ef31d463784ab055f0d941f44177879e050c0bb897718e211bc29e82ae92ef181430186070c3e09a423389f482ef1814303817717990a9e29e89f082ef2f64134853d08de27c20b2c1650286022403e860716fa2e540bb8b61054e2dfc0e8802912ee2e5c347808b010616bc2dc84f309fe2e341ac8353070210e24bbc165172a022c0448b7d16c205dc0a1860311150a9e0b28b9516c22df40bb81430116022430182a7172e222e2c2869589e61a3e87a81ac854f05945be8b9516c204ac5b881430112181430182a7171e11bc29e8ac10c3e2e148878b7500e219fc3cc869d0e4a0abe1cc800902660462153c143011601f430290ab073e2e34178830509fe2e241b09137067d05de044807d0c0e062c0c881d116fd05962dd85af01a605dc153868f052a08e4125888b0d2a0a54069812b02ca318c0508239055e06ac0c68bee855f050c30286bf0d761d143c386970df20374157848509161b640bd89b88d2b05dc153868f0472034c2dd85af052a092c445897f0d2a32ec3018607131e3124134898912ee26124c7c1430116022403e86050c0e07440e6802903a60e7c87183c9194d1a5611c897f111604ac0a1808900fa1a544c7861f079e45f2519d17900e1263e30390db17e6074c0e6497f8116022430185850b0213cc2c3893796b206ba445c12b0286022c044807d0c062eec51986b70d761e5c3c386d10df20abc30f8bbd0b02161c1018ba68d2b1814303869513011a3e095897f17521a3c0bb80d3011224dc153888b131d28b6038867d0d021e5c3c386d10d76080c0d685870aae13cc516488b8fd2050c044807d0c0e44045b68c7b079e438c0e981cd11152db604580890c0616142c084f30b0e06b45acd0a7040525fe044868f054e05dc887808b011201f43018607179625fc5f285850b0213cc2c382030daa1e1c35d81ad22ae452a4f5c1d1178d25fe2aa816a854f1a3c0958089054e25fc5d4910f173525fe044868f054e) (ReplayFast.packedGroup 6 0x6cc1b28a0313f630ba501c1b3003227ec60b9133186527ee038867f0f321a7433e87970cd20064085908b00a613fc0008b8f17e60472480cc4f2266319a479c60b0c1a0234040860702160f7c1b28399120207340f7832d00e219f43cb86690e5e23cc1ee8365065a0e9c1f585891459240619685af0b6e145c304860b0b3227ec62548f398262fbc633818d14050e6604683650236180c303839902a2436c6178c6305aa0b6416d82350e3224046244719811a020430381d1039a12160c581d322450e66046811b0c06181c86a82d9046a0e646178071126a23ca1ccd1390236180c046860721aa0b6411a82d505b60f641b280710d021e1c38c86bb22160e648748c22873301c434087870e3219fc3cc87250cfa1e5c39783650032180c17c8b3507320cf4279841f0afa2fdc2c381b507de127c242510b811a316417c833d0852442c5c1513991e64352425c4f3109523ce04680810c0e0d9408d860305aa0b6c47981cd03a601c434087870d76438c88ec11b0c06023430382d9046a02048ac8c1291e7180c61b8c0f00e2422c479867ca1ab0f6404683650c0601c433e90d50f2e13cc397857d0b0e0faa88cd1172232447489c9133054d44e663a83d318dd44ce30286030c0e09a430f89f4a23b445c65983d31939446662183d3187d445e1ea83db1925443e1ea8cb098f701c463d867e854f18143038c99189232ec8558269054e329a880c05700ba0ed2242c6050c06181c4fa89ed090a27a287fc2f9072543ee08e800100a5437e02380c8a1b7053c0a88c78a1ab1a043c387190cfe1e6434e8b35144a310463850a7877e429a491c92300e130ae30f8c871576108419a8c2b070e29421c8c391072543463cc872497a32f441c950a78c0a0f041de897ea11701c433e87970cd2014c001868e990f187c24e4c7b8f321c941c94c41829e006400482f9023a09a459d493780e2450406c47e98236180c30381f505aa0b642c0858505b608d42c384f30a1e1fa449b8c1e983701c433e86810f2e1e1c334871918132f4419e4bff8c0a2f9602e839e97bb1cbc1f449fb986e303c27f89fa93ff053c4ff4bd98b120faa5e8c00500a52f3611c910497972f2c6478c3f077a2dfc6494bcb878a0efc6208b7f19412e6e30181f322652d663038c1f187e016c0f99160967731045bf8b3a93ff028411c81fc8033181400c846716b242ac64c8bcb13fe31e45cd9139028a456a5cdccbb185e0f340c88a0389fe1a3a4ffc14f04d232ec5e68605215632641e680710cfa1e5c33a8c6322d227fc65883a517362d324ffc6030c12182c30383df0b121664501856313fd2f2e00c8467197618145ac90ab19320f346248c2f09fe2f2c63c814f179a1814855916919312f3630290ab19320d841b28c87074232c25e5c11b0c06181c02d81f121e230bc0e882d905aa074c0c5823505b606ac35b87970da207ec6314bc5837e001c08b4b9b83ae2e225c7c83d18f528b664e8a2d19152e26017806496e3127c24d40198c0a00642338b5900ba42ac1ec8b7d073e326462482f1060a321c01a836116e232c41d28b4d18c630bc0eb81910372014c5bac76d0d8d2dc61df8b7103ea31e40a78b6096e30efc30185810b0a161c27983eb211628925acc46708da329a5a2c203214e43a259ac3bd05f228961b2833e920343a435b865b11e71e5c27986d1111615f232ac60700b6074400e865482ef316462082950c1a18243058607012a024c5ec82ef168a07ac0eb81768cab1834305860700b62e240e640198226044408a8b350caa006404281f5173631e200ccb950236180c303801918f20b6416a823505b62404479488b8b0e080a00cc60704d22e6c624801d0032074232ac1110226222c51283df16ea07d40f98655187204ac627802f03ae2afc0304a25911618143058a2500ba0f641cf82f1060a0ee402f8b7503ea19545ac8b7096eb28941ec9130944b222c2378b35022a044408d86030c0e2dd463881f505b20b5411a82db1202443c5ec488b88de181430382691116007400c801f010a021c0e88a24966b0454089804b171e2e6c59a8c789737046c306860b0c0e09a4624805b03e607345be81d1185e329c0c58c0900662e6c65883d517112e6e30183bd0d1e01c4279867f0b0a1e641ed864f223a32625c7c04b11162e3c59a8b70971f012c445811102260f2c5cd83df22da2e3c32a4b9b88de012c44586050c162e6c02e83d9073e0bc418283b900be2f140fa8b590ca92f162378b9b00ba18141ec839f05e22d648858c7497372cd46384b6da1f601c259ac1f52215222e237811302361834305860704d22cd45b6805b03e607340e8818b16fa323c44583d31713023c04981ee96fb181c02d81f303a200a430283d9073d222e3018c8f1942308c1ed83c111152cd6134811102260f2c5be8b8907be2dfc59a8b8f805e45fa5c4c3cb08de046c302860b167601741ec839f05e20c141dc809116b2023c0f98c4296fb0f2c5be83df16fe2f1c59a8b85805e46025bfc3d50c0607cc8b54b7d879611bc302860b0c0e2cec02e83d9073e00a417883050772017c5ac8b3503e607425acc36522312cee650836517fe01c40198b588cab31e463a8b3b08de195259acc49166a310c23783a518811a1e343807096eb2e542378b8e8ef718143bd4b718c0a31bc63c90ab08de)) (q (ReplayFast.packedGroup 6 0x181430186090c16310c2cc8cb3110613cc49c8a029107016c038867d0f2e1b4430389230d1e08d40c58201039e20f60e981fa8fcb016c3c086071079124605390db0f3601c434087870d7619fc3cc86c50d3a19f43cb86690f0200641968883111612441348c17130a2e3a248c5af0b6e145c00c86050c06181c4f889f50fca04744f78007013a158c0dc8b6f145a074c0eb804709222d42445c5af0f3616dc196851721b61e0400c86050c06181c4458c1718722e3c02d84ff156e1a3c55d818b0ab2073c0e989f891170064053879b110616bc2db832d0a2e436c03886830ee21d0c3028603111630cc6158c2e911700643cd85af0b6e0cb428b90db00e21a043c386bb0cfa1e5c36887810c0e222c02d88ff0b0e27e410181d30402073c11a818b035523fe2d785b7065a145c00c86050c06240427f88ff1405240600c80a711060cb4038867f0f321c9433e87970cd228b41d090ff1955222e19686050c06181c6258ac709fe27bc1528aba907b074441e81cc910716bc2db832d0a2e181430186090c16309c2cc8cb309fe23fc55c479b814e436c3018883222e1e6c4458901182e064434a8a00920301c433f87990d8a1a7405391170f02006430286030c0e09a44fa811d000e06e40ea8be910bb01c434087870d7619f43cb86d10c0643a434a829f10b9222e05390db0f3601c434087870d7619f43cb86d11106445c3c080190c06309c63a819121d21a5411a857b0402222a3cdc901014e436c441911700e21a043c386bb0f362cbc607859300e219fc3cc8725014e445c00c86030af624964928694910727cc4418781003201c433f87990d3a1b145278c1704d20474003912d0371293e34087870d760f54301915709e628062c9857a91071e040538c2718ea06440a7888303aa300a4f9c781003224041ea8b7f1872053c0388bef0cfe0d843cc8c3b0d3a1c941d08c4107262cea480c781014e181c6138c4318ea016c0f981d1039a053c41ec18b03a6220a3c0c78102d61e04053916d18b91e060538c5d189e053c3c080710d061a143b887450e861dcc41e8c5707a601346278c67029e006408d8c631202321c30f8c37083e126432a849f00f2255e4ab85870ade0dfc279835692af0f4c1bf8406907b1e0400c8a4e8f03029c62e83d5189e053c00c80710cfe1e6434e86c50e4a1e0462b839917360e4461b4781989e053c0538c5d00322dfc61b8a0117e604741b38361013202740508c6118a62d745c180fb21bd029e85380a68a7f09a411c8980873318148aa40a7814e05ac86d80a70a7e0f7c304860b0b320e6400c86070f022e3c60b883d0b12294402d84f313f21a3c0e989568f03029c038867d0f2e1b4429f83df0c12182c2cc80190c0a180c30387810b122b0c4f987e98536080a3c0c0a700e219f43cb866900320e641ef86090c16166429f8781009a1fa43bd8c33126a014c1ad836f06d632e4645830306a227ee20f843113fe2e5a49ac0710cfe1e643928019000a0e4a41ec605171e31bc61c8589215627ea3f4d0db0c0a00641cc80a707be182430585990a7e1e04855808d0102181c3f48b8f18e2162455e89f90a7a074c0e68c388fd3006405383df0c12182c2cc808d0102181c41e81d1039a062c0e9888318661fa4617488380e21a043c386bb0032438c0d58235040120f6038867f0f321c94362869d07be182430580a70b320e6400c82a70fd21dec1c88c4a8fd3181430185890c3e2b0a3c0c5b70b5e327428b8a508a7f0f7c304860b014e16641cc80190c0a180c6278c5718ce42ac62c8c630c3e14fc0a780710d0a1d143b986830ee21d0c33f87990e4a19f43cb86690032187c24c856f07ce2f4229fcac10aae2b0a053c399014e14fc3f4811b0c06181c0fa82d9046a0f6c60f8c9902a22c4c0388935187d14fe62b83db0fd1029e86d83990a7e1e0430180a718de305c5cd8c3903221a542bd8587110627e2053c3990aaa006430286030c0e01c433f87990d3a20f413489f113ea047400380a9014e2d644f784cf0baa140c4e9875a96b3143c34a8c1e907b0e6429f80710d021e1c35d87810f3630fc5f7804d0a1e0d6c1b58353060630ea3cdc60303e62e6c2c284f316b11e0600c86030c0e020404683db21b6307c63780710cfa1a043cb87870da21aec3c084f30afa161c4fc820303a608040e6823521d230fa3c0cc1f22ae2d6229fc555003218143018607189e315c0a790ab07b62e6c62c8c371402304c0c889f113ea1a54038853f13de19fc2ea87990a061a743ad811d0f3602a4053878087330f7c00c86050b6e16bc30186090c160cb41cc859921aa20f428b8a511406304c27f88ff91fe2ada528c5891405293e19685af0b6e145c3028603189e304c6338c630c3e13fc55d439987320d9400c86050c06155486a829503ea16042c285210a3e29441698a4ea1ab436c63dc365184701c433e879717ef19a402a4bf380e219fc3cc869d0cfa1e5c33481b30032280487d4bef80e21a043c386bb0cfe1e6434e867d0f2e1b4433480190c06303c61c908b00a613cc00080030af604740d58587052e080a4fdcc710a7a2af2479c2f918f50e661b2832d07be00642db85af0c12182c1cc85990a2e23cc0a78b8f140616244fd8c4e940718143018ac3157a158c55c49fb9826447427f865a91e70e640b5839911e6) (q (ReplayFast.packedGroup 6 0x1b2c3a2867b00c91bf63a286fc8df3053c8cb86b78d6e43a235fcb270d7d1ade35d87870df11a6e23a89ba8d031bfc39642018f2e1a6a053c0a7040200645874481801a1e3435f4201803218343048b0323120bbc872801915fe2b9c577815305ba4614571809b16360f1c038867d0d021e5c3c386a50d2605cc06b80d9046a1204100468d8136035a342c4c1080d161600c90848a7f056c047439186060caa0e7c05b2101029e053801915d5029e053812c839b07cc2c2412d80322c0a094c0710b122622053c0a7025200648428b1b0c3e180c3028a7e8253006458f40a7814e06cc0a781cf0922181c0f9805b039a074c00c860315ee4214441884b13f1029e053808b0c0602245fd40a78032029c587411b878201c2053c0a7023612440a7801915ee04b48428b1b03220f1c09480fd0f321ae437b8391188e08021c8c04b04d2053c00c82db232e08d40768099023a1a843b886c90721124600c8afe873f1a0c03840a78c12183417780190c0a181c57d8aff15de421413480a6872306e40ea8af28317115c2624177957e0192096c5bb0b5e092c00c86050c0e2bdc5738b03210a14fa094c7250d8a1a74237801907222c0a08dcafb00331244096805d0252006408d86050c06181c5d08ba702ee2e8c0f882d505b2074416d823500521c641cf417780322e9c5d0812d025205ac094811b0c06181c0fa83d905aa0b642c082db046a161c5a2412d892204b20b2c7710d1904b609480190236180c3038ba1174e04b402d90f103e207440e982d505b2062c894412d80322ecc094811b0c06181c3428ba303ea0b5416c82db046a2d1487485870d7e16042be874507aa0f6c279871d176e2cd45d84129803204a42488ba8825300640bb8605025242ac00c812d1762307c872877a825b04a42488165071600645de8ba115960f344f5812d17fe0c145d68361211504b600c8bbd079a0e2c565812d1741059630290ab0032046c30183d916fa2ffc013830520ea2eb45d88ba1174600d41b080530cd21e5c33e86b700e2455c1df84f314022eda094c129092200645de8bb3079205dc038867d0f2e19a400c892f173d04b602d80190c0e02340e8818b02ee1a3a094c165025a046c87781288ef72f345c6412980322ecc5d0801917622e6c5d1819102522e9c30286030c0e05dc5dd89770d2a21742bd858713f206d423289f482cb12440968019176600645d0913103e62e8c0c883c50c0605dc038868f0cfa13cc3cb857b0e5e161c2c98bb706ca0faa096c01902361814303808107760f6c0bb877b025a02b40b28b670f0300c486c41658c0e0204302811b0ef604b4056801902ee0f541dd80710cfa1e5c334878102ca43845b44781a1c22daa0b2c3bb003205dc04681648ef700640bb83d507b60eec0468bb3176e05945d8468580322cca248c11b21dd121603889fd0cf90e6688d866882ef054c0ab8b9521ca2eea0b2c3650c06059403884f30cfa15f43cb858711ed059689b8b34825703f40c14019803205ac0b280190c060eec0fa8bfa814f0b744e6401982ca00640958c788033029c3038605003212141348491073205dc100825f10b505de13486070032181408d824f04a6273416e8be3012a060a053c019014e12141cc84910d0a09a40bb81b30c1a18143058607156a0e940eb81eb11f905de24282690c0e0064302860313ea059424389ed092627a41e381b30c1a18240bb8c8f0ef60804177817f10b51dee08d85bb0b5e182412580e70862093c36cc18309811a162488399090a05941e58c7902ca0f2c1e2801904d206cc30686050c16181c65383a503d62d340eb88fc8923059405386050922324c8558ca1078e32c2248c165014e0f2c658439982ca12441cc83c718c5080610086d8892305941e58c62890b0594242918b19760f341e4860512fd12160b281cf090a2cbc1e38c48890b0f2c62441cf87762df45cd8bca82cb073c0b58603039e07d4053811b0c0e1e042428c2707aa16042c382d505b630bc0a88164890b1e04242811b0c06073c30381f505b208d416a82db014e43a435f86b70e8a1e5c34286d100e2080c0a88587221e1602242c1cf03ea1e04053916d0236180c30382d9046a0b5416d8c4300b643c40e88485184d073e05390db003218143cd80710cfa19fc34087970f321e1c334869d0e4a1aec24881cf0ef631d46378c17171e42ac6389157160e13cc17a908318d51dee86d801904d2126608e81f78002013a0e7c491014e436c038867f0f321c9400c8605039e31d46378c17215631c40fb908318d60a9e17a839283ef01c433f87990e4a24920e7c491014e436c3cd80710d0a1d143b986830ee21d0c00c811b039e30cc60f8c0f184e01341e98c2f0caa321c30f849900f2107c24f8956839f124405390db0f3601c433e87970da21e0400c86050c06181c44581f700b61f94441808500f2023427982a70ef61fa45608557158627e429b81d306a600a40e747e98c0a181c2b1855d0fd227c23bdc6830ee21d0c33e87970da2046c30285bb0b5e180c64c861f158212642ab849f0406464416d820117aa092c07e8188854f01c433e87970cd21dec64e89352106014c645835b06da0d5c4fd8cb883ef12443cd8781014e006408d860d0c0a180c30481f7189630fc88c804d054e187c40e808f012a0bbc4dc8bc69117) (ReplayFast.packedGroup 6 0x74602d81d08393016c0e441cb80b6072a319c6030c6518c630186308c5b180c31642818c0e0a02315c6030c5518be301862e88e7181423944758c0a11d2238c60508e10d4e026835281db012c07640f3809603ca07ac04b01e901b602b806c81e3012c07840ef809603ba278c5c709e10a1e30382868507181c141427f8c0e09fa093c059024d049602c812488ef181423b4355809a0d521abc04d06ad0d460268350910703e45c9485d861642623f3c01916351e6e00c8b168d8b006458546a380322b9a33fc01915c519b61d7861a890718e430d411783ea449a038c483022e3f1c80486a31ee23ce40a28ff11ad61b3c73e80f900e1046e3f381ba80e302ac02580f1206e122c0c881bb12661b1c36284f30f0e1e64336867f00e2046c1e590332056420c2189027137640d2367c09d025e1b2e018869c8d473fc40c88f39201203dc73e86cf1bf6075c01b8135104d08ee2a7861a822f120c11d81171e6a3f047f78df7029e09a40c881bf0d961d1435189010d763dac098885d03b23e5a35dc04b02b61aea08bc1170f363cb46e98f311e46075c0c8888a8f371e6c4418d551be63d9c01782dd026245244c2c1db1f2525fe4e2804e910709a40c881bf0d8e1e1c3368883125e25de027802f1bd5220e6918883199d1e6e7de8d451ebe37bc1348131005e075c3cd4117822e3cc46f98d5501ee1dec7354957831a3e4a3bdc1350d8700c404e869c822f03dc08b8e311e5a343c6e9819103ae06ec19bc6c70f0e19b4870411781ee056c025814f04d2045c19b86bb81fa03b219bc269032206fc36287990cfe1b1c3c386bb0cda194c0a7802701321dec341807122ae0eec27986c3026a00c40068053066e0d6c1a98e048d8713cc1dd8dad005e0034029833706b60d4c746468399ce04d466741179bde39840eb809d026a06f4392811681ef056c02580f7221108ee241823b1e6a3f047f7814f04d206440df86cb0e8a1a8c4bb8f6b0cfa39d407c867d1cea02ac02589568cfb027409781168477120c11d8f311aaa053c3678f6705ba20f473580f90156012c078900105ba1a0c0b984ab09523ff47ff83ad0cfa00d47fa46838d521aac3c387710cda1a0c027811b006a1b0a41ec12f138a4382367c0fd02b6012c0768013126919f62188ff720020f2c038867d0f2e19a4029836506c21b0e7fe83ad1fe91a7687086898cd6157e3cc868901850f963be86ce8477120c4bf883d0d3a08ec68786c301f238c211dc191009609a44c981bf0d8e1b143c387990d7619fc35386d30dee03e4134814f1c8a0b740b9919100e21be48ab82ad07ca08ec2af8487215d1a767968f5f029e09a416e869d01f2398241ec04b130a20f468786c31c6202ac4abc0ed0156010c06390d3046223da361c19121c219a43cb86c312ad20f60258993137220f24ddc03506da014a4dcc0ab008603224c9c19104d206fc36287990cfe1b1c3c386bb0cda194c0a7809d0ef604bc691803100e2455c0068053077613cc178832f06b60d4c7bc483d832209a40df86c50f321bdc369867f0d8e1e1c35d814f0096391416e807122ae464415683bb09e6161c2af861d1d3a160c03c8089107a03b24c2cf2d1ebe053c13482dd1fc226144c4c7990d8a123a4c2c67f0d4e1bdc03882ad090e05ca34ec12f0d3a05ba4bfc48312ef03f443a4957837624e60ea8f28926b024402b806d0306154c492c28f03cd20f6009826900ae06fc362879900da1b4c41e4901813202ac08b81351ce923fe14888f78aa6079a445c1bb0d8a1e64369885a9107075c098885d84d206fc36587450cf61dec000806090b70b740fd482583ae06ec36287990da607ec16d81828ef7053c134877b022d1a7635586a70ee21e64364869d17891f968a286c48f3720940de472d8c8e0a3c83c469b8aa60ec2241c4831f8e402479c8ff11ad61a6c77746a188f205c234dc14d0322122c49981bb09e61b1c36287870f3219b433f86d3009e015403881ff006a0ccc396449982360f04255867d0f2e1a94397817303f20fb2245c1d51f39120e2418fbd1a8a3cb476b8269029e02842458b38891f06fc0c78f8a891709a434f86a10f0e1dc433686c9037e000c02742b18142053c1348499023a3f8406ec48b03fa037424786970dfa0ac2245c48b09121a4e51982b089331a7c3c386931325120e241869b04723ab47738cff1dbe053c1348191037e1b1c36286cb0f0e1e643a2866d0d7619fc37b86a3035a13cc24c8f0d00e20eec08d848f07960f3c78482ad1e023c3c049908305ba3bdc75f803500a60d6c1b68f0b0b261c7625b84068d371f946878ead02a64412241c79b09061a6c7e08fbd1a8a3cb46f7826903ae06f436587450cf62e2234dc2390e3a3ab2241c4830f361a6c0a787e51f823ef476b8def04d202840eb81bd0d8e1b143c387990d261bdc06e82b109163f82429c2f1066e107c27983bb1097404c1acc04d06b11f963f2881d84d206443f4c1bf0d8e1e1c35d90e88fcb3b7c6aa814f22091e6e7e390091fe235ac6fd878d83221c6601781d70e3206ea396c3e3204e40ac841903289073cb479a8dd31e62075c241469b8e5a1a6a3bdc725037d1cb63968f2d04723ab2396c14f0e3a3f047de8ed71bde09a405081d7023a06f4392c8530d411c7611c8ee719fe3b7c6e08269032200bc0eb81bf0e33))))) (q (q (q (ReplayFast.packedGroup 6 0xd41ad8333075a3bdc81f86f70ecd12664ab8935012227c43f4807102361b0c4418799104a27d40a284991f6d27d63cc8fb293e70d9460d49f181ee3c8a49ac957126a27a2412c145032206ec49988250d8e24ac2798f090eda28c488880a100aa1d9c1dd833306b6107c1ab904c93d303dc4abcd0f0f323ca249ac7e9023624d402186c2926b06443cc81451f662074412485b8c02117a412c1bb12ae1b1c495876d22220f8c02a46c38f321b0c0978e528fd304e479646858782407a19bc3c12001046e07b81390236024c6c381450d09046e038813901ee0cdc0a2811b020a36244418cff0142010c40e819103761b1c518885a8d0b064449a82992112209208dc071027203dc19b8191028a1fa44f489351b0e0eec021816700da074c2a9811b12ae079c16d85870c2608c413285390c021a124f4c043053242244f4497781b243cc08c49358782362a3f4c235048e1fa467f4825926a06ea341c683059d1c6606186cf82ca195a19bcce7025e02743678d3481ef04e40c880f7066e209438c8de0904b0cdc07b813900e2209403c879902ba0bac4f7866912ed27be0c89121178227360d581bf046a099c1674825866e03dc09c8071139a040c0c8815d104a27b63cc8dea939b0cdc07b813913da064407e8107139a075c6d68dc11c1a027401890e1029a19a437d912b2242192c1dd80d922ae0bc420f842509e60d6470249cd832224cc0dd84f30d8e1db44e649ed938a01c24f5c38708c10cde19b80f70f323d5a19bc0f702720cdc03847978eda014a19bc3370f2d0fae1b783ea93d320740dd49cda1c201544e68e9906de0d9c74b90831d190cde3cc80910322040c07e83371ca63b2c0e9809d21c200c40a6806d0cd2192c37d8017008a44ac89083bb1f4a03648ab82f3083e13cc1ac8faa939b438402780351d091e660ea8798938b05748a949bb8b92171413246c3866e07543618e5293731cdc36d433783221e640dd83371ca51e3e16882cf0bce1a0e0fa862a81ef04e43c780f71a4507a605580ec81ef064466781d7126606ec27986c7211228c4493867b035608d40f480f719fe053405080d90532107c19d83bb1afa0d6417883030cb200ec6b941e9999e1a0c673803700c107960f4861903c91e3e09c80710f1e348c0c8815d012244bc0e9811b05b6262608181828f1f1e3c6914957a2a206ea367c19103aa1b3c0dd478f82721e3c038493986060dec195478f99ce1e3c49ac1d51a691e3e175809d032206ec3638a310f1e03f40838cff1b12053442dc0d90846362a367c6c70d161b3a3f4d0e9220e264a367c03d01851a8613382db059d04e609c8f5f00e235143508def03ae04c401780610e2e19e2350c6cf1cc2220c76b86a103aa3e2a350c14502661a84001803503763f34363892b0eda1b4c888805503fe0f8c3f446a1828a028402786690cde080435586a102311e660c7803303762dd402741398f3237bc7c581d70072063c0dd90890cf604e2184c70905c10c1e18483070b8520760e9806c8fd30eb47ee43eb8b120f0c1f547999a8a01c40ae87991cc21e7e08187848f330274018879701fa041c0278ed71fbe19a40a6912b01b2108c7f0479785d61e3e048815d03051b2631c848b8bce18aa158c6b10d8d01c605380710562122c79a8fef2012064413482350fd1122e05380710562122c79886c91be635543c78f93005e1ae433b81db027304e4030478f846a1e3a3c1c66b0cee018a37bc41f06ad1b2615880a700e208d436482b1014e01c42458f311fe235540a786f71ece0b7441e8e6b046a010c7f890010f061e3e4ab81aa8f0743e489082990da20f0442d8ffd03a6158237bc6f701fa1bdc11a89570f051e1e25b900107823ff23c1c15b035643e433887828f0b010c49a4783809e00b449a46f79fe2053c11a91051dbd122e15880a700e208d40c886f721d21ae4495848b03751bde11a819121d21ae449581bf037609a449c46c9a0123cd440e8fee891f459419f42b19e5a3f1c7de8fc104d20ac46f781d7037a422433d8b891a890ac67968fc7029e3ef41348fc1014e01c411a82b11ebe0b7415589890ded0ac679682b11dae03f479682b11dae056c0a782690122060c24782db0d9245bc15540dd82ae03723bfc15122191df62e991628a2301342884773828e437221bc43708711dc6185909a8e030f04380476b878e44d2346c1470d191d9e0a380d88ec3051c882475f877e28923aec60721591d663c787828ea71e3c3ae46e78f1e1b9a3a5c78f0ea5194e3c386528d631e1c358468b8f0e1a2a37dc7970df5192e3cb864a8e471e5c3b5470b8f2e1c8a384c70b0e111bce38586f28dc71c2c37147498e961d22180c77d06011d563be87668e8f1df43af47218efa1c823a2c77d0ea91cde3cf87368e871e7c3b0470d8f3e1d6237fc6ff0e19104637f84108e7f1bfc3a347358dfe1cd238ac6ff0e291cf63a287728d6b1d1435a465d8ee2197239dc7710e851ce63b8873a8d571dc4355464f8f32193a388c7990e211abe3cc86ae8b471e142d147378efe168a23fc73d08fd1c3639f847e88231ce4208465d8e6e1042180c70d0601003632e800c8cb3196400646578cae0032329c6530019193e327800c8c97192c006483d828a20f24c9c0a1224919f60a2867c9203016c85a488b80b642ca119c5c90465) (ReplayFast.packedGroup 6 0x115421c4c538a96314a631c5d320fd31862748c5d8e8a1b8262cc78b0bed310e147805700b6310a62bc78b0dba270a629c05d00ae0ffc1da4c4f80ba016423a4c4b81a60902624c5090b8507b614881ec988f0a3c02b805b03d5310e2a681ea98831d543784c2b899613a2613cc27185530ce6198c408ccb174c3324c4180fa008407a81970ffd30fe74081351bf9309e6138e3f026a376a61dd0b90f4530ae6158f1c987318ec3174665848217e43328794986f101c1da4c3388f61f1a0cbc05d00b2065a617c5d3041e0a5c3724c2b9c5604ec6e64c27825e04c46d34c1f826a378a0cbc41308ed06560ca81970b85306e0c6864a8f0f0c0c3c34c1787920be427f83449827028449b4c0f81a22f92601c3c70df52fee0ab917297e7129c24d4bef82c209ec0924be98baa188a5f1c15d011d2f561ed83568e0b0b8438187050dba15a4835479d8f3a1e225e8d07d0bed2ec60258bb089d7132c2754bcb972a023c02c90a4978f2af42a14bc58b1a2ef6331879097772b2c8364bb78a9e14ea4f8c9f106792ece737853d1d492ec6026843c975b0f6c3154ba9812a02446d74ba7877e0d944f88342861f0c3c315851306a52e8e29e83949743162401c8b66973f03f421c4b9b9fd60f2449b4b97807e030a5cac05b03e2023a344c36d0d1201425c9c09b0142366a5c7c04f171b19ac33b8b889707075c5bfc19103712df631c862a96eb13745b7c5ed0b852db603481ea96d70bd417990128fcb07ec3f281b896d3153c2784b6783b644fa5aec58904052d660af80b101e92c5e1eb8b1696a3051c89e80da969b058413d81f1059d222e13d888a968b150c59dc295167306cc13f4b35a16e1c12599c4c909d12cbe320861a81a3104c23940cb81a2004c0654b278ab2188a58fc1f105ad2c6e2e2863d066d2c5e18583529627139c587c74b0ec92c2e31e861a960f1b8c1154b03842a429257fc5ef087d2bee321861a95ef081c14f824095e70c941dc4aef83e20b5211dc5c704752bae26d84d900552b9e2d9847095c70a3430d4adf8aea023a565c7d705c12b1e0fa857e958709cc30d4ac1841209c255ec5690ec92aee2b485f89573132c2a34ab787b215fa55ac3c90df5294602b8091011d293e30c83b094670c0c1bc8350945b2b7c5f24a25945a05345124a2d945a3aa40aa8f3c945b054c0a781571d6528960a8814f1de5280e4f8833e940304ec03049fd85ba0aaa4fdc2dd13eb0a6437e82aa93e30e6402849ef93de405c1b6900c93df0d841b3901093db006c09349e982be02c4092497f88ae12fa3ccc2dd029225fa27ec25301e9035e0a9823901ad03163cc81910062438404d86690cd644845e0884521d206fc11c84fd018927362098470930b056409240b9824a43b405c8470890312040d64957829e2db225cc4b90c35220e218837d01e2220c34e4935926a0f041e5904c926b416c1df90508a2b144c28a85c2926702240c1488d8bd218aa441c24504920c36187830d0b85214e38f833c909708e404d90e9220e035a413c3d306a5209621180d88fd315cc315479f831a24bc44c81aa8f0f0dec1a9478388621a723bdc04b02c6023a37bc5e70d1718e431743ef8e6a0fba342c19122e60a644939089139914fe025853e8933180423042b7856e023a19bc54b0c350ac60c781bb0562069208bc1630096045a180c17100c619dc3534139860e0caa095c3010b45046e345867881ef22340b84071a0be0f3c82e406780e2046c0338fc11fde3cd46fb8d5f005e1dec73a88831dce053424c4067823604ac07b813900ce0cdc6f9867b805e04c43c1804e867308241354337832227b4017833680cf35540c88ccf03ae04c40dd90890cf6019a19bc13103ae209a07bc12b023603dc09ccf311ba606440eb81bb211219ec5c48d0e81ef046c03880f71be63d9c6aa802f009e19ac33b81391dbe220c7358135130a018209cc02f009e19ac422866922560bac0ae814d0142036437d83371ffa025409c8e6b020606243c38fff0846400209cc135018504ae79681391f79046e038811b1f823cd47f78d5f02563dac19c868520351a761e983508d0b0514342804f0cd6211424c8ee7110639d404e812f0185126605084988d0b00d437b44998322013c334912b22421bec32580d910a6455a19cc14506723b9c4418e750062051424c433981420ce40198f968673064402786692256448437d864b01b2455c1dd83bf05e2107c3f4412b9e6a3fbc095869d1dce39d4018814d0d0a0284175815d03221e7c0288669225644844f7864b01b2455c04682f1083e0ce43f4c4f310951e7e175815d0122060c08383ad203a0db480746f7875a403a361c5970b2a186a342d01b0933013c33486850df5046e038811b1f7a3cc46aa84991cd6220c76f814d01421a747b38f93031a24bc01987730cd219ac32783bb2256448417880d9035a107c19c84f306b23fda34ec15d0f3d1266798809d006212647b3812f0d39126624c8ffd01263cc402b815d02563b7c0a690e10cd21bec3619003079e4002361c3bb03ea023c0268ff70796400224ccf3109323d9c0a290e10cd20cdc37d44999e620cdc0958edf029a1e02095c2eb01220574095411b92ae12644f487e900e2046c361888300860514049881d032206ec49986c7125613cc3b68a312222013c02a83bb0002)) (q (ReplayFast.packedGroup 6 0x51c66f804d19ca302467783cd09fe44dc1a28009126d13e61ad846089eb3dc424f8ea501b60d6c02684f51e5a360227ac35b1d4a3cb4043807506b6036c27a840718123a947af8d971a9213fc291880689eb0f847528b631ebe363a052c4d709e1028e888868f0c9e140427c80a3014a1cdc3c485f50f7d036e1ad8ea501b63cb406d83e106b61f0c1b0836709ea17ec3c587930ea21b743a484b308f21f9c3fc906118122084602822f0d8608c43ed4821809600cc4108fcf1fd63b6c1d08147009e3f7c55a86689043208477d8f1707420f3427f8f0b1be60be41c990d10d7120860c680330ec2013c11b86690cd608b489086af034e3b9c0d647df8096408c7758f99079a1dca27ac3e106b61fe43e1836706c2036c1f0835b1d4a007c0078523104213d477784fba08e302482544f5879a1554752836706c20d6c3f3833509fe13d427d8c291fca3f3c63a85970742186c7ef82310fbe1efc0258edb02063d8c0a38b511736081c05289b904591f0e7528f5f01b62e141f0835b0fce3a940438075009a414c2038c0920b21f0c4108faf10463bdc7be4823809a012c78287730aca208a3e1c04d1fae414c0258f05192a17ec3c587930dba1d24259876108fa08dc361822d04621f0a5c2c3e106b63a940438075009a3d7c8298523080d2d8e1ad8ea51e591fc63228cb881b70f841ad8ea5009a036c7478c091d2a3d7c3f8880f006601340258e1d1d1e17ec3c987490966051c23e892f0cd219ac55a86771d1a018c1d28daa8fe3013472840db87c2036a3eac08300ea3c8a06dc3670fce0d6c1b0878d0ad63a7c7438e6300963884752801f001e007422d90970656107c72384e31caa051c019892f031a19a4335912b0d5e036c3b381a51cee08e405081d303aa39fc719888b1cd91e3600f800f0b8e0cac5b1456b810e01d420385970b0e302463a878d1d1639c41e687d50ad63a141d28cb91b52424471281db1c9d15ae72e84ff079a021c03a84070b0e31d4042801d05f215ac29e8e6915c6072a3eace5d1d1613fc1e68587010a00743ea8e8505f215ac29e81d11cd11f5672e8e710b0e021400e83a50d8636a45c281c91cd2075c8ab87f117111e362c383a1075a1b0c70f87d50f1a3a6474e83cd170a385c5d9c1071c7d1e3670f8085003a0f145c281c91c2e38fc0838e791b622ecc3c68e6e970b020c03a801b03a60a3c09281871c4a38f46d28b851c51389602589f903fe1b4c33b8b891b3a051c6cc47d5810601d4025801b1cb638547308da1078a00bc3ea81d3051e05dc0928187029a051c78d47d59cce3984042801d039239640eb853d0fa9387e041807500960a3414481871c2e38e472d8e151cc236840a383c5005e05dc8c081d71c4e09d472c4e178096385c7128e4d1d3a36d40a383c51c75385e02583cd1c2e391470f8f8b1b5938ee01790d89c2f13fc1e680850096007417c856b0a7a072c70b8da31c763e2e017814721b13dc67528f5e9ecf3a9422d4f57903a07fa08dc13b02353c867ab8f21026a377a7abc13b025e374277bc1031c7d0f867ab8ef707c23d9c3da836f1ee201340258f071f16013437d8669125e43847284f8b820e01340a38f7e9ee301340258f051fae3a440848faf013624bc334912b01ae40bc17590909ed717343104f679eae0dbc77b83e10f6a013408281031efa012c0268f050ee63eba7afc449101d3d5e77b804d1b053cf620f845a9def0f9c77b880a9e730bac0c44f358a7613cc6988f31831a1a3a796c10508c13ca61ad845a9e47041c0c44f1d8536432a77bc35d06ca3bdc6bc4f0f829a304a4f6c08313d93c3600f800f1ddd3bde00f800f06b63bbe297832a9dcf13242734edf847228da76bccc119b632f40988cd89983330466181351a11330609d812f1981046e031811b0185280e005800314053b2e388866a9d7f013475f836506d63a0a75fc04d19ca0d746714ead8a6a205a277c01f001e13bc1954ea9809a0d8c1b78d429d4b098c3da4e97960e2cca740c04d1b2e13fc6c04e7da32a07fa3d9c7bb0f66110c3dc4525810e01d428f8525080d39d6026804b1b2a34142128d829cd7175473547f98096013421e808700ea101c8308f1320aa0d9c21287f89cd715748574e538c3631d6043807518e938fe0418075030938c636184069c570b7c6fec7090f4d31e6145861a9813021c03a8c788e3719bc38d8365181127f60a489fc8cb7196c0d646e5829a053c3724dfb8b7a17040cc4df7851a0a026f9c18d03591e5e1f487970e651c4e1de839306361c4c3934def87b60d4a3f4c6370fd11cae2f4862c8ad70e542b5873d0e5537ae237811c9bc7055414c4091812201b26f0c4150622170a4bbc14d014204bc4bb4ddb959617ea6e9ca7b08f623726e6c59d0b3611cc238810b071609b462085409b831d0c36d4d8b830210042614d558c860ffc2624d0f809605fc0844cbb8f161d442734cb98c0e0a2430d45718ae232ce2f2862a996317bc2e14cab8c8e428261cc4cb09cd115607385ef08aa329a15dc5e9057630e2653c41308e22c5c21f4ca182ba2e52589c4cb1626150264ec557099e150264cc29f05c1324e3a58778991f132c2748b07960e1d5a645c2950c59321e17c90e698f3164c2034c758b2a101a638c7c708f6313c3ff4c6fa0e2188a635c5550c61319e2a4861a88ab) (ReplayFast.packedGroup 6 0x1db44978e5093131dcc72847dd831a06aa3bfc9b905f519ee0da90668cab157428144f58aba0a7c5f444bb85f6036c1ad84bb137201343628d65075612d430d84b71c860134672804b1c3a055404183a1075a3a346d583c70cf638bc05c804d0096387472f826704e639ec739823913f512ee1ad804d05f6036c02583a1137238747468155078e26e4300804d19ca012c70e845b083e07da17dc0db00960bec27a84bb0efe0f2c32a8d031a92378c69c90f9031a06ac11a82391ade1f7444dc52509791f7604180751712040c79c46558efe2ec41ad8363084219543d988130206397232acbb10ca91dfe0268bb1009635fc6c08cfd094e108c4098655973612fa25dcbb1009a012c25d865506de3c0c21187b904c6040c40c84bf0892204a32ac04d0096414c78283c10f1a195477b87731ef919560418075097a12fc32389888977012c1b38365102a3c4217dc0db06b6012c17d801909761dfc1b083671cc219543ee8e231dd63bec73383ab210e3b3c7618033075a052c1998dc48fbb036c3bf881505f519567308bb10096399476d8fcf1cce10a432a477f81b60bec25d801917620d6c026804b0efe3f5c72f8ed5183a0db42118e671f96195636186548eff036c17d84bb00320134025877f17163c1470e836d1cce3bd41d590871d923af41d0803302963c040278c030cd11dfe06d82fb097600645d8835b009a1dfc73989ef202e315473383ab0846186c2cb86558caa205a3bfc2fb01b6055425d8bb1220a2f3411a823d046e1dfc21187b904c6096c40c90c90fb91dfe00c804d1d2232548178e670a4a130430d810305d61ec42ca85531cb21ef2292c0850106191c31c82d6897700645d8835b010e02140418075009a012c20384bb181214947488c951e0a3f5c82c86c302aa0f3c5c28f7d0ec22f3411a902f05ce0b3c14682731c523d1470481310efd14961ad8c09176212ec0438075080e00641b08e610d8615ac5c2852511360f2c0258edb1ec61dcc7c6489b86c2012c40a8ec31df6052c1d68ecf1b8a00cc199481587961f7e0aa87d3885207da292c7df1ed907de37d89370cd207da25dc35b0f6639a4221844704c6207a17dcceb01b62ec41ad84bb05f61ecc0818525084239a2292c04d0096396a17dc35b176201340258d811a060f2c0aa84291a92012c681804d1b0230246cb8e81102a149417d8818897733ac06d8bb1010a0134025801d1cce12ec6b18d811a060f2c0aa84291136154c1d787d30396385c669489b97622c543cd8d490096340c0268d810c36398c84385ff0c721fbc693881910360b7417d90ce8977036c6758e6717620214026804b003a226c3628b091aba33f421184bb0c36154c1d787d30396385c66644bb810a020c02686470c7212ec3f78d2105ba391c3dc489b976210843fe465587be021c04280831aca0eac1d681ef0fa639b430d865511361242736c5ff0c8e18e440c87ef103641a45de82129ccf184c5c284c099d7036c5d8835b009a012c33f8ce119ca2b8466b8ceb07960554214835f19c60eac73387ef1cd20ffc40b83ad03f232f40bb803919b939a61ad808700ea101c409858708923ab440c4e679762021c03a804b1cc6101c3d986c305da0422731c6470c360bb426044f5809a13d47318e9106de3a3a731c36706ca3a7a27ac04d09ea339272ec4a91a49396e67e8d21084612a44094e0f992a0db463e4ced99220dac63e4b899762012c6938d8f1a0612ac214881296a3006c0078291018d0bf627f8df281b7036c5a88ced1712383c11882fc9c1f0d6c1b083671cc2383c72e8e5a9cc335946414e5d86ce0d8400c861b0756412272dc36706c20d9400c835b195a411c277861a9713036c17e8b51171233b272cc1f90f55395e3f581f91015395641481f90fe539360268f891bda392e0198b8f83b62e3a5c4ce0f0032013482b8c9706da0dbc822905509822e145c44e0f809a383c80c83672041383e0258e4b06ca0d841b38fe92092418478a84bb1f723e1c1d68033028e0ccc7074e4b809a3f647258e4d1c9f054c5e64e4d8c7e18e432380850106013481882d71c9a391412987be9c9b094c3e04e4b809a012c7834ced96a2036c67682fc9c8f35a412982d69c8b1e741094b858206006c0078b849c7b343471bc28d024938ce1af8d5c866706340ed83329c5301d4007806c866705dc03283330cf2249c0d64e25810a00740e981c91c2e33140ea8cc69c3f174c8b890bc846308c46bc4e1783ae076c6954d798036003c0674d65803e003c2e3832a99db01346ca8d83176239d41b1835f1b2235e467686110c26191c32187ef102e35941d681f903de1f4a676ce75176213045cdc1030f712e261d5861a970b08c40634b63877e153c2a58f3496a326e417e4ab59ee60d947ba49b98036003c08280c890473e141b28f7e81b7036c40048218f161fe636e90bc8fcf01347eb8ea91fa91e367d7836f1f590bf60268e9319da0d9c1b0836506b60bf4750878d0cfe15aa17ecced06c20d9c1b28ea31d423a2425b8e4b07420bf474d8e37078a0be44f6846307261c9c3b6892f1cad0bf61d6867b1b650bee27f917322ce0d1400482fd05f607f411e82370f8717d427cc7370f1113d6675836319d1036e1ad849f07c2036c7528f7109ea33ac27c810719b6116c674849f06b6107c280c04b19ae))) (q (q (ReplayFast.packedGroup 6 0x26c6a1858502e21aa4518868d01ae08d42b54585827a00ea2b5c5251ad108c606d823109851406026804b19fa051c04d8d43010a020c28081710d521a9c518911f0d1a035c11a8d6905ce0b3c13382730cfa3432280c04d027633340418075009a006c007812f1c7a01b2180c13b060108c601d804d0096036c2808d21017a15ac118858382121ed2118c03b07be110430083730e421e442fd87bf04a601346c18601096a012c67e81471a862c2436287e3047235a46ae85830cda186c66680370461160e042808305ce0b3c72a828d0fb115ae1ff80da8a0301340258cfd096e12e66c184231b010ea6131845a81b7036c131804d06ea360420f8f2886eb110c22382fb9d4a207a06dc35b083e01343d9845d1b0100ee1ad804d01b60bec1d4803b06ea12e43ef8ce489730d6c02590970fbe335c66d84290a010dd61ba83a90efe19fa24cc04d1a3e34941ae8d2089230d746a341e399a20d7466540a39ab60d746b0403b87520dd417d80db010a020c026804b003a126405184910ad61b146b88d2119fa339408384b7097205546bf81e30782333401d8d5d02ee074c0eb81cb1aa515ae248835b009616142b58ce319f6347c0aa84b7097235d43008b628ad7160c25b8d1b0096160c25b8cf30852336c0828601097612d42c283cb09220d6c2c8861b0f7615aa2c8c04b19e612ec1e586190c9a0e8c2798d23226e1daa2c1c2f306ba16141e58491093e021c042867f0d2a34940aa842909721a1c38f873f068a126c27984ff0c3a364c2c8858283c744bc0f1878481470ea417d804d014626e4672466d896a19b23ddcb511c5108c6042804d003a154c1d181cb1afa354c1e3817703ae3572051c167075208c430884c30efe0ebc0518cbc8f570f2c0b3871f068a13cc3264695809633ec1ae8d008463036c1ba83a905f612442c282310c3612d44dc867f9d7e33a22c2c08701060134025801f003616e42d786050d462ffc83a843f0852161440844918036003c2e4919b15c1028e17d860105f60dd41d4849901b6052c19983cb0882124467181051a62063401c868f065e028a248c0db05f60dd41d4849906ba052c118833308520f2c0b3835b0cfe2bf42488d611a5a12d40c6861b0d2a193233fc2f306ba0f2c0a58167093e0d6c04380850d0e1c7c39f8345093613cc27f861d0c9a07bc3e781db1a6e34ec2c985828c9b182c308861509861b0c5db4333809633ec65f803b19ea0ccc67c4231809608c44dc8cd6846310a41e5814b093e193433f82310296337467089fb13f119fe03a800f103919362b5823119c115ae2b5808300361f3c14682911af204946098cd88ad738941458d7919ba076c65e449987520bec4dc8cde87530bec1ad804d003215ac33f836b0752397c7ea8c1d020a126425a864d0c360ebc7268fbe8c9b04140268b511c521eac7c48ded03b63efa1d4c67f006a15ac17d80db075219343de84b71052052c25a849f00320214041804d009626e45b28e1d0c3624d43dd8761179a39ec11a82cf051626223ddc2e70f7639ea4c4c04d00ea003c0368dab0096387414980f7179a04c473d82731c5d24d6026804b1c3a2d9400c8085010632ac1468761179a08d41678e7a905301344dc8e428f7b15ac17d835b0f7a013484b8e430fbf041424c47bd8c9a0d6c33f80350ad60bec06d814b009a26e46048e95079e4362326c3a90cfe0dac2b5837505f6036c1ad804d00963a3c7818ced020a0554300864d08c11eee11c87608c9b012c0268f030032021404184b91ef6130c3b086470c722f3411a82d7205912e65c284b881ef03dc02743a98cfe0dac2b582fb01b60d6c32683a903220634042804d003a154c0e58f908c9b01340258e1d1d1e0e8c3dd8e8d1c860f1c4c443a985f61804082867f006a0d6c1d487bd0b2a153c29d84f30c991f0676486511b7d1ef630884c308c10ea633f836b0ad60bec1ad804d0f763eb480a867f06d6012c2b5804d06b60bec3dd8f03006a036c2a58bb709e606b435c90f90cee378c1e389350752194470347bb896e31d233fc56b06ea0bec06d8075009a012c7418ef51f9604140aa867f20820f043dd87bd1ee61f0487a81ab0472271481247c1809a3f2c0c68fa28f7b013430090411d06041422081670f7e130c32386390c861ec43e087bd201a162416e90ce8f77013482081051c7e2ad425587ba8cff0dd42b5804d05f60f7c741810508820dc430087210f7e1e442fd456b81b60bec1ba8361102a15aa32fc4950e7e1a622b5c04b1372386a1bac2fb13720dd225dc04b02960554679437581b612ec17d865f0ad619fc214849f07960c5422086010fbe33a41ba83ff0e421e442fd882913f633723efc2fb01b612ec32f856b07961f7c33fc04b1c420eb425b8d991c22052c70c804b19ae00bc70a83331c2515ae32f867f09760d6c6b2831505f6110406d804b171210a466b856b1c412e2632f867f01b612ec1e5835b1aca0c5417d844100962e242b58e2102aa07da5c4c3cb009633a466b83a102aa339c66f8c0919de44dc60b465f81b612ec1e582fb06b6012c1b28cd70852197c24f84ab212e336a32fccdd0096335c0aa89fb0cbe0fb24fdccdf031a012c66b81550d0e1cfc24d868f0c3a161c043808509e615742c18cee8977036c02684bb0efe3a3c0268ce5009638740aa83c122e6) (ReplayFast.packedGroup 6 0x3c0c027866b0cee0eb43e0406183b60182062c0db0076031402681f70c02041c2208031009607fc0278669225608f40d38ee50136035c1b89006847b01340188fbf0096013476a804f0cd208f47e281530df60ef472683a71fa508f60838370834f1efc0b38031009a012c87086690cd619c489591210d5e44ec11e85d30bea1e443ca87470e120dc41c6818d035a069c776809b1836134428182e116b9069e890818d035a0ea428184d10992306c0d380bf0f510ea65ae83c3053a1bea1c6c04d00963b247cd809b01ad0dc6041807522a508f6026804b0f5e1e7c0d5824f049a3b2400387b10f5a035c38241ff81b6031402681f706ea180408387bf08820c547ea83710e421e442fa8fad0ba61e7a0fbc0c501b6013401d81ff03ee041c3da423783f20b920ffc04d06ea27bc11b81ff0b2a154c11e8e570f9d08f60bf87b483ff08dc02686c5047a0dd473181fe846f013411e835b010e01d463a840703fe165c176823686eb041c25b8e3e847b0d6c5268e0e846f0134362861a83ff013436280850106012c0ff8e0f046e3c147eb809b21c219a4895820101ae40bc84890870ad6415c7a2815113261bec06c823509120b3c133811c846f0134025836d1dea026c870866922564244026804b1dea3f2c06b90250d8a421c2b590451e7e054441241ff896e1f520fbc1f706de0db482041f7a0860dac8294175820e060a062c04d018a3da401d804d0096031475e809b1eba036c041801b21c219a45e0912b01ae3dbc0ba81f71bbe3c845f781251eca099c5c141f78076036c062804d00963af404d8f5d21c219a489580d71ede19c489d866b0d5e4484018835b00ea003c03681d30aa607fc0fd82db009a3d745e986c51eaa161c0e98085010606343cf81a5035a08d427184f3059e0b5c29d828d0c6a186a0bac04d00963af404d86ca818b00ec06d803106b6013402581f7018a08dc03781471e063b941b5816921c23bd4335866f0ce61abc355873502ea012c0268ed5003e003c1958ec909c606341f681f9034908de06d803b00620d6c026804b046e3c0c04d90e10cd203dc895849f0ece107c1ba812b20a508de06d803b006203dc0b4c49f07c104ae1d4845c818b07dc06d803b00ea0134025800f027604bc0628f031c0e3d0c0a3806d03a6006c041812504ce012c0268f031faa43845e68669205a2f045f78b7f1ff1031601d813b01b6013403a804b001e0dac0628dbf1dea01b41d381d31e023b941de90e10cd219c437d913b02d207ea062c03b01b60dac09d804d018a37b47e583a71fa60ef43b98f88818b051c01d809b0036036c1b587bb025e04ec018804d0f7a37d48708761179a19a4335823d046e37e48958bef0ece37c4062876b0df610341c684d502551ef606d803b0fb20dac02683a7208a0f043de47d9809a1ef41e083bd20a11ef60a387808f7704bc026804b1e423aac79f8147074e3d041de87808f6702140418273059d160e1f085828cfb020c03a801b001e38dc036458382761f2a0fbc1f7028e012c026814b1e0d14061ad8275810e01d471841f781b600ec018835b010e01d413a84070a0207dc33e85828cff1dfc4df90e08cfb01340258b8b167e026c08d41f7810e01d41ad8407009a012c1d683a50b0617145c58c7d191a0db464a845b0b26107c64d83c903ed160e02686c50d8514061ad808700ea09d420380db007614042c38031010a020c026804b009e19a433586712256080433b913b0efe36fc6fa868d2322080c11a8df905b60b3c13982670cfa3742280c08700ea0d6c13a840701b600ec01883ad074a013c33486712276161c018850100ea003c7ab4501809a012c7df8ee5201a3e5404d8b6b183509d606d803b006209d438b86a884eb127c06d803b01060134025801b02e204ec2808ded1e4236fc092858304e609d46fc884b1be1160e026803b01b6140409d804b1b7e026c6f68031017a160c1d58e01074638140278de905ea306c3344583809601346df8b3f0d8a186c70584b5021238245d887b28a0304bc041801b075a0e94280867f0b06049a3d9c4230f71160e1d2804d0d8a160c3c2c5ab08e1160e05e804b0cda160a33fc04d0d8a2ebc79f866d06da3d12280c075001e01b4097803101060134025801b03c20a340928f411e4e3cbc79f8f2b1d560bd4497809b0ed619aa06dc04d0076012c67e809b01b616146c0867f1a42051c06c8a310d521e143d98d7f093e01340258cfd028e2c2436281710a0204ec3368ccc8f67127c026804b19fa051c04d80d914621aa434c873f0106006c0b8812f1a1a049c2318d83078212523c2c04d009633f401d80db0cfe34840a3809b01b228c4354869722761a441ad87b31afe0f840b8813b0f0a33321f0c4ab07c11e16026804b19fa051c04d80d90d2e44ec84e878507c60e7a3d9c04d1a42021c03a84070b0e1ecc01b803f199a0eb46b847b38cee01343bf8ccd0f0b01d4007806d03a601340ff8d5c8eff04ec031476b8322193a353c03700c519fe02685851b02012c67e809b020e01346a1804b19fa020c03a8183030a360c17584b702aa35a46bf8239078207f2326c43d0f71161622084b9809a012c21e87fc81b701340258cfd01b612e22b5c083003608c6139812481b7036c20f835b10b5036e08382310076013406d81071a42012c67e8147093e)) (q (ReplayFast.packedGroup 6 0x1a4433b877f19aa0f2c2484489887e116a22ec48919a90f8604d8d2902aa0f2c22e40d7818a037403280a3020e00ec04d83e109660f1417c80d71a82347c6b381471dbd035e04d803f0972345c68e80d70d22193c0c68d14897300fc04d84b91ab234f406b86910c9e063469644b9828e00fc04d835b097234fc30082dd0922107420f8173093e116a25cc147013645cc51b86530472063469744b386b6348c6a28d5f1ad6051c16e8239083a05cc51b849f079a30246c643e1818a037403281070076026c1f08d231a8a35cc0a382f3007e05bc327818d1a690f86042808307c20b9c25c84b300ea003c146806c897318641db4491828e24da1f0c0c503fe037403280a3020e00ec1ad83e1092231d41db449183fe041c25a84590922051c24cc1551a511246248861b06b612642c88d2889330be41e281f70d0e335421487aa892318541db43e1878a026c1f0866d163212260aa845d885224da1f0c35b010e01d4203845d028e0f8222ecaed0d850f861ad83c5126e107c7b341ff810a020c88180a683c712d430d416f8d220f8488840a3818a019405180dd020e12640a3803b0136078c0b78169083a05ca0b7c1ff020e12640a3809b0106006c22e80d704721a5c51886fd0d5227f40b78267025e0494688445d9aea00fc1798107093207fc6b68147013610740b784b908ba355c3b5911083c7019406281e3077e11720f1c065018a028c06e810709320b7424481e303fe051c01d808300ea006c007849106ba05a46b384d502e204bc0368d0b03a604945f782671aa206440dc9089053113560a3809b08391246083849905ba07fc300814701360d6c6ba8d6d05e600fc20e91110ed6355c25c8171093e124225cc01b025e2fbc68844b384a60b3a248c09b1e7a24da244c0c500ca03740838499028e00ec04d813b083a05c40b481f708bb0f2c6c8441d8d521a9451886fb07c30cc406c41ff89223502032c0dd020e031401d836103fe107403283ad01364384334912b01b63dda032c41d007600c406e810700ca37647a68b8f1eb5019620e80dd018a00ec083809b07c24384334912b01b63794870866b0cee00c422e806487c300c404d83e11ea1117604d90e10cd244ac06b866b0cee00c400d83e100c6075c09a8f531e9e2fbc78c441d818a122401d41ff818a00ec06e810703fe117420e4489828e026c87086690eda44ac3b3833122e51176300835b0062026c027866922563cf43b3441d86ca00c404d8f611eb20f860c6892f0cd2448460d832f03590dc63fe8335100d07fe083809b0062013c334912b01b60d947f380db06ca035c0ff42fb883a170a0ffc04d0986208c81d8761046a149206ec03b013603140ff836706ca037487086692256036c83040dd807607fc062809b017a012c06e810905f60dc21d4c13b025e37521b8c0c506ce0d8482483a107c10bee214837081bb03140ff803b01362ec417d83a101ba1ee421483e085f707fc062836106ce205482440dd807602f417d8d0f1762059c24f80c503fe0d9c04d83a107c205541e5842901b60ea43f786990e7e17ec24a849b0f2a1c24170829f053603721f0c0c5007600c41b38fe920ba0be4870866918363ee21d4c42907510bee06283e105f610a45d883a90f710bee06283e105f607fc1b3803b06ca026c05e804b1d4a1efc084816709661d34384845d09123f9412f87f321c219a489580d705c112261ad836706c2398400c827488bb020c03a82ed030d0f86043807506b60f842038587007607fc062836506c20d9c04d845d1f9e13ec87083cd09fe19a4895872301b6035c722856e88bb0d6c043807507c23c3420343e1809a012c21e80c503fe0d941b383e1085241821f0c03b03fe03141b2803106ce026c05e804b10261ee42fd81090f26059c3a484b301b611f42af869083ff07fc062842509710ea6131881886e30134025864c83ff00ec04d80c503fe349c0a38371077e0cc41e28d8f01b2362434883a10cee35dc01f877f074a334a1b8c03b03fe349c0628147013624dc2148e7483ff031401d83711b1e0efc1f083a902a607fc6b743a9813628da0ffc35b018a0dc46c7835d1aee0ea40a68d130ad607fa1f0c3710752352411a8239113635ba1d4c0c506e200ec04d8d8f077e42446a482eb1ade08e40a98a3686e32c543cd80c500760d6c043807506e2101c1d4864505da394a1d4c075007603141b8908e871b18dc30d43718136020c00d849f176236540aa83cb0852036c34c873f0f92125423181271a2604d42378cd3074a362211ec5b30b82092a0ffc4ef018a363c1df8b151a921e6c01d809b0c3617fc31c86431ac62ec46ca81550852205c40c881b0b1207f411c82d283ef00dc0a38abf0efd069e35a81a481b7055421480d8818b036c01d804d03ee03140d3901706de405402683ad1bea00c40ff866b009d07fe026804b1dca3efc018801b0cee018c03281351f2a3ccc0ec8fed0f3e2fbc11c9006834f03141ad81f70076036c018804d00ea007c00781a7075a1f9c870866b0d5e1e340c6832b09c620740d241a7834e00c402681ff0fce4384334866b225619dc11e8e0706de38220ffc3a10062013c334866b225619dc72681ff047b013400e806300ca04d432881d303ae0e34793888b1f2107fe0268e0b1c0a055460141a7806201340258f0506de) (q (ReplayFast.packedGroup 6 0x37da3c0c34b075d1dfe14d86228cfb18ec33e476b8b8a2cba3b0cac1217e270a3aec6370c611d362ab8a9c8e931e742fc4729866a140a17ec2fd14b91c8e2ac90ce84df11141374713904241b2385c7550f4a188a137c26f20e641b2382c32909e11bf62b482128d470a3435146cb8eb21d920e6c3ff097a130c0e686c582fe117a358c55d17d11a9e0ac808e8d4719b434ac06903dd19fe2e6907e8cfb18c431785e5090119e603c807703a2009409246758bc218ba0e6c5990a420732336c1c30242023a333c2a522ee24c431146558caa129c2588be08cb707cc2c0465597be12ac65a430f885e0c3a328c101110519362ea86548bff0bd43894455882611522cbc3c117e5165601c86508b2305446f545858c72130201bc03714010a9e1de82a68b0700dc3bf457d853e430a2bdc2890eb915c631b85708ad7148c29b83528abf13fc20e45258b6a09fa0eec1a103b914062b485f689f7070c04744f98026009c19544ef861a209a26acabd0bf112ee2c78bbd0bf512e68758050896b00c43cc44b3842a0a2c140449985e60d02240c3d908bb07cc2bf441d9406196a1f0c19103610ebe2f3841308690eae61f8f3a87530ea460f8f248667176c2e885d715a50cc6436847b105d0c0617e8a5b0aae297a17ec55d0ab2295a13ac4df005503762e680dc84630c0c34e41ff8c8a16620fbc50f1bdd05be16a888d059d05a60588bea81ef15ec046857c818b157431187a30dce1d4c11f85a10a090216022806c81070614655818280eb173c2648cbb0bed018627c85f680bf13fc0d6403b80c2017c062803b009601d41b38edb1d9e06345d890e103fe19a203ac04b1a063414210804b0b0a340a030c04b00be03140418075010a01840b480f702de33ca07bc35b06c203dc02586a3010e01d471883650096020c03a8ec102df041c0c2416980c20214025805f018a00ec1ad816900620d841b280f702de07dc33f8dc283ef012c351827482df0d6c1b080f700961a8c04380751c620d94025816f074e3c241e290e10cd21bec0a58f1282d3017c0258061010a00ec0fb8d0102d204f43e541f780962b94351850080c3021402f80c500760d6c0258bb300c20c541b0803f0d2a33cc6048d07079a07dc33e83a519e233fc04e812f028a44542378d0483ef012c6798cbf02760ccc25d8d0480c302145d9804b00be031401d806119e633ec0fb8d01075a0e8465f8cff006e0f1417c877f0cea1c2c1c9846313da460467841f780be012c01d816903ee32fc33e8cf1025e1f2a0fbc583007501865d9804b00620d940fb8ecd1d8224bc334866b0cee3ba4890804b1db206340d6832f00c2370c33e8eaf013a306a030c13b00c107de018804b06b6021c03a840706ea161c0fb83ad046236dc75b8b671d6908c61ad83ad181208c4018804b009e19a433591210cee1dfc6dd82fd1b9108c6018804b0cfe36e20fbc04b1da6302477f90e109fe19a48908df31d8d021602f80c500760d6c0fb833106c2021407b8031096a12dc24f804b0d46186c33683ab1d763bf46de814b060103de0258d65170d021625b80850106012c07b8231028a05240a58eb31de63b7413982e7059e3b4411a879e8463012c041801b1d8a05440ab8ea704623ae207bc031096e012c07b8ec50796436207bc361009603dc1f083af1df90f8602583ad1b8e0ebe1e5878081ef00c424f813b01ed0cc60fb84b70096017c35180c500762b946798d0509760cc40f183e1075e32fa1f0c3cb00960eb433e8cfb074a33c41798cff013a04bc23783930e5204621d7c04b00be07dc06284b71a0a12ec1e58cf3007600dc09d8333809633e4888867700c233d2198c4b70096341425d8cf707560ebc19941f780be07dc062816f00760cc43da43718cf21ac40d2433186b6012c00f800f020e114c679832b09c633d40258cf7031a07fc0258cf7031a00f403a800f0cea1ab43bf81a5103a32fa0ffd121035a13cc1b841f786b6031402f816f009600ec042801f001e007401883651db20cac2718ecd031a24bc33586af034a074c77481d503963b820b7c04b0d2a0d841b28ef8825716ac2d2843e80bf017c3da411b88e62f9206ec6670c41035e01b83008147055479840658d7206aa02fc0c50076037403280a301ae017c1df811b020e345c0a3809b126e10a46a5411b8076031406e80650146035c02f8107013604ac691816f05f20cd468a803d023504ae095803b018a127c0a3809b083a04f40b8412b818a00ec06e80650146035c02f83bf020e026c095841f092205be1df809b093224da095c0dd06b604aa08dc18d0901017e0fb8107006e026c02f811b1a2d017e0ff8d23078a0be424c81ff006e017c04d801b146e05bc11c86770ed634740318d1917de33020ffc0370136051c198877e83ef026c0fb83ad199e0f1422e41f783fe041c692835b028e361c1e28d471aca026c248841d146e107c11a82391ada3d9c24f852502e205cc277812f05b6186c3d98d1081af028c1d380dd0742019408380c50076035c6928d1b19860efc24c803702ee076c68a40d781460e9c1d080650076026c06280d719a20efc22e40d7828e00ec04d84b30189028e03280dd020e00ec04d80c50146035c1f08147074a07dc66584b382761a9c198c67702dd07de1d2803f096610a419881f719a912ce0a3809b01b2) (ReplayFast.packedGroup 6 0x2d46715862284a30acc10d824b04a203ba59ccbc504252cbe2ae858a961f086c59c446584261e2483884650f552c2e1ed835095c7086c1628280950b2a1423e88da8f8306842e68ad68cfb18d43e04525851219f431d852495af29641094ac38b3a2c1a55fc54d10b522be23e88ae956b41f42fa4a738bd6170a4b9c97308fa22b2526c29f02ea12b425082e11bfa430a0bac29f20da0ff43c484a520e2430a00fc01f02ea28de53c847b11b5007e29a801e92c311ec4b04a038ac609bc87b8be89403152c0ff479d922611e448a42778a9a07fa00fc79d02ea007c31b854b04ee1e623cec52f0f392716509899388f6231a3cec1750f3a1f2653e847b11bd1e763e484cb0f3a0ffc321838b0a9612f422089930b9a17e43c58763146d264e0ba888394fe11ec47047c982ea1eb653a847b11ad1e760ba87998f3211ec23c88d48f3329cc23e88d28f272f4461c427787fe1e7200fc54b0c6e05d400f860700ba0a3442d87930f321eb42d282c704ee220a3cec79d13262f94516801701211f0e3e4826e8f57158c2ea86208d97081c3e141758a9605d2292c2b90a4905d629781748a8b0cd422389c48a3f1d943a9850282eb147c31b8a01126a15c40ba854512362a3c54b875d1355151631b85450aaa24d42b886070716280c33a87ab04e611cc2048a4d040e2afc55a8a8d099e1b2a55fc9171232132c365c5dd0d9529361c588f1156a269a501c38b1406293255dc121059211cc2d9862e94072ad45468a0315252ad626581a10a822c3c6154a03899e280a52ec5690f19293648b891f1232132c501c78d157a1502500c51f0a8a15542b8838b12d2259c26785410eca15a42b889670f1a14d44b649c5938a17e24fec70d0f1127163c8889b8e8e140a3aec1a109921d5e63086a28e6f13242e7907e8d971b2c2a0467f840e177439b45458c6e181c3ae862b0b66169456184728a570cb4281451f82ea0e2c3ab851f0b8e14b43f888cd11c2225c46d88a9118e14ac46f867f11aa0ffc32184bd0f3a11040b385448cff0e2c2e684490bf21e2c3b1826f0a32236228fc75702ea0e2c454867f11c2225c46d88d70342132c28f84e9138a236233fc75711b605d43ab88a9112e238446b867f11bd1d5e29787568f9f11f45444757873605d44fe85350c860ffc25e84410f3a01741c5875714021f3c50181a1149a202444d8a1a949b190c1ff838b1499280e1ff879d0c86201444d8a168f9f0ffc3ce86430f9e226c4844a0187fe1e7432187db113625423abc7571402280c48d8a8f154206842e685f914b31e2c36e822b0b4241fa501c1671406151454981a1149b132c615874f0e8628de2a087d58aaa16622a2c5cd0bf21e2c3ca87630e120b942cc85550a8215142d081d50fa9280e48f85cd0bf21e2c3b1826f0a462462500c75712d225b4862878b0ec609bc29189668eaf25bc5518921152a2aa40d08c2b0eae1d14371879120d527f60ba838b13da27f44fd847d150a2a0448a81a10996147c27489c5150527f60ba89ed13f611f45428a811512245433fc1a1099619fa4fdc47d12c527b623e8a8a939f38ac40949c58e9e1d0c13749bf8ace026c248489b85121fc46c585ad02f6023c0ff82b5113526e61ff84c2913707cc13f488d87fe12f23e0c5e10c551e362e785f68ed70684351c207045519b6144876a84df133c2b18540839b0a2410d82b3050105d6303838b051a1eac0ba8637126a1e643d6885b0b5616942e384730c5609ec2aa888d100a202440787e10996174c3e0854082eb222c1cd8607051a1eac02e81c30d2a05d423e88e111be1f14047866d1136034414a82c311a209bc45b417580ba0a341ce86950736181c3d586a30f1a05d41ff86431956073483d81ff097a169422780d103ee19b4025843e8d47181c14687ab101e1a8c5444175851a1a543c683ff0c8641ec25e879d08e604840ba478d838a070c0d9839b073a262402e838b151620044b18a850b9a023c015866d113611cc16184090b7a269438282071502132c3658ab88d470ffc351878c8cc30a7c330499387a20f642cc49898836048c239457b8b6a15ea49ac2c50bd218ba498c60704362dd244dc4730b8237da446c05d07b207d4441430986121e9a292c5250c5d222e14681e691072db4047485b8c0e2b8a425c6030bce170a414c28f03dd20965f283d10771208e0b6883690431bbc2e68aba903f0a3c3b5481d8eca1d2c61c481b852e2eea3fdc6350ce9100e01d87fa87fb0a7c5dd4277851a070c00f87e90c5e2f9413b82c9060a2f2c0348402810f0ff4047401f803e021a40cc5c50c7e186a40bc415005520564e785f49027176414f8622810f021c5f247ef858a1fba408c63919651ff61ff86430b311fce1ef858a80c3133c2e780608fdf17a431947e78422431c10947e387b207cc0e8802917c913562e784d519391f7e3dd86fd8dfa1e8a3ecc5bd0b6210d2093c0b1024d1f5656b85fa8cc3198485e467d857219f23e5c3f909791f262e687c18a021d923dfcde117c91ef63b187770b151eee2ea855d0c411ee654f855d152d1ece2ac856314b11ec62ac856315311ebe222844914751e4e3f486370f25100e20183b88f5b181c16487988f1b0a3430386430f3a186c650878c8f57171458547a987fe28b23cec64309851e6631b862f0f27169430d478d8b5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e645928037173a076c5d247cb82a63402250c4a1088216942d58b9e89431f2c70d85c5156229940b385a50c1e2844537852914d21e343c4879520e21c2417082950c5e29c425087ba8f97110430787ca9c37386c687c4410c1e223203fc5ad0c2e01fc68782ce9c4305e42604e1d9c3a31f41b38b049c3b0d7c1b68b089c3714dc70d4acb8ba62b2a70dc5231c362c5c2d584710f31386e22085c5088616942d584349c33171c1c84e178b8a21e2072c5a50b56039421c4ab18b8a41bc5584e158bda092a5c7c4cf0aae2e3a2bdc1590af534a669490669c2711dc4f4843e9c2306540e54e0b83f2382a707c1f90bee1e443ca86630e12382e2c682df191715546454e0783421372702c36b2021380e2f3862e99e705340a28cf29b6f36dc4974df98c0a186a6fac2a5041e09aa6f8c5590a8537b635c86770b2937ae05680af08e537a61ff83b09a33016c0f98d189b9704ec0978dca8abf0f342af4de582921a1a6f1c62f01ed37860f981d09bbf0f4c1ab4ddd8c760af43174dd59bfa32626e8c4bd012a13026e7cdcf173204ec5924dcf826a04bc5944dc99b9204d40978ddc9b93373c09d8f1e9b87370c6d54dc19b8236826e3c647098137166d88e35026239226e1ce43026238ba6e0ce27026238e21b8c03903b60dc42ca46d78d561b5a6dfd11f023136f605080d89b77028408c41c9832a07226dcc73507d136de8ca81fa867f0be41e2833e9b270e2c238426d841e09b26c8c8ed0422240a6c3c18f03aa1f92112c029004e08941834d8389e637ca683c0b11a0d35f61eb830b06b12966005868e90c7218c0b68830924b162c1538cdc8b371534492423fa25608fc206864a89bb29642cd84dc94b329642fb4d799cfa014a6b9c40f0c9d090e1458232847f08fc121815301b135ae2e085b50871324e2c58c9309cd35963a387a49ac315646974d5f8b1a055c6ae4b2b8d622cac599419f833e270a6aec3c121c534be3aa8d2e9ab30a3c32282ee8f7b1ef42a04c3b8bb230ec8614d5782b2016404a91429aa70bd402086569aa305542118d009a970f1417c833c9a8f02740a2811882e312a40a581708d1300c43444d4585e60d7c18d4d419a821c0a6a1c2971a7d123e1e6818d091d35063768d3e8a4b152c2924d3f841209b269ec10b22ed306e3768ac0977b2ef42fb4b418066306c5a04d37877e1e5a395c6370e5534d61078297047d34be6308d298366079a3d4c54b0f510e36301838c8e0b154c38246758c6a19d2372c1450dc9123e27f848f00bd348e1b5803500a127c635e866f22ea013a38dc71b06ca42743b38009000227c268fc639098519d62f0862b03ea19d268ec5e50af218b268dc2910c35346604a91269a2f060415e4acb959617da56fc57315bd0af615f82bd011d2cd659a8cfa9a2b022404585809827015c02e83b6955b016402e8476843b16cc2da80ba833308740cc4a398b9a2ab2426c29b1099033602380cc940b281451c4aaf8bde304a199c333155d34466e085429a1f016402d90a4860b01741824d0b8c0a342a477c29f053623ba686c29b04d9342e10f8cb1882632c2683c15f01dd34160af80b101d9340e0b086e8860b0c140154d018136036267fc1f103a12ffe5ff80a6955b0ccc5564cfd9e6e0b747924af78bb22bda502ca05052e271a67dc29b05c133e61ce83b099ef02842484cf58bda087c2e1499599ea265210cc217043200aa10fc21d043d274612285c2843f087c015499593a20a944ca49879026261c311485f852e217a67ac29f130f0a6c4c34cef80f6022c0c44c5798ae084a676c0b3087533ae14d86b0955f173c5574ce98dfa3daa15bc29f219d0ad615a82b696772cec5934ce79222111c4854ce5948a111c5354ce3940e111c5084aad8baa2ab2670c07900ee0b5a66fc30306a93376265854096772cec6304cdb853e0b7a66cc559178a4312394c5570e51335e31c84bc99ab380c7d34b5183f22d42668cdfd0c45333e1fc818a96cb0b1c5b2827e998710041f9808e95af11145334ac383422b5a26ecac309d109d626e827499831bf45b147498b9a1d22583c445122113ae58384ea85cb07e483484af05c91d6610385d90eb132fe2a583b8903b20746304c6f98de17ea65dc58913f11b2e2e986ca87270f241c94c9b8bea31be83e8c2a866f18dc19b477598de1dd24e7c29f0ab2273a63ac39f0e761252385c70b18c3132c2a14c5d8d4631746154c3f840e30de0d08c8e966b2cd4116408787e2021a60fc04301991ebe2e887ae982f02d40784c13882a170a3e1c5591671119623287c298130e2c18a83b097e715644094b1fa14a2c7c1404bef83f216325efc70d0ee918862ac85d90c412f463c887470a092f1e2aa862a976f063c32986c703712ece6068656973715642c54b6f8b8e135c5b74b8f978e17da5c4c5d90c4503162ec80c4970b081c2e9823e80e7015c02e8073010230da3d7c4cf0aae1512221cb850f5e110a0e3c22104fd007600e8199038e023a5c2ca651512111c51f444394de110c5244b83899e155c2a14b7f85020a0c02d822096db016402d828284430884111802a96d7136c0cc457b8af61522412c825076d2d9e0fc82de96cb07cc31649b38ba2174c4d945498c760ae4317438d8b8e15241c64b638ab23daa5aec5c70c0e088426d85c2968b133c2b18b4517d1) (ReplayFast.packedGroup 6 0x21344274b4385361e5a4c1c29b053e260a59ac0b702492c9602390a896070a545c244fd89fa0422401d06d2176419a0f6c05700b607b21d4c3a91b891f1e3e3847d18a6200a574cdd50af92b3e2a9885a956b082459a410f878a321a086c10d021e439a039c54f00e60c94609428580b6016410d828493b304d46ec48d59e42370a0ecc8d503b233140ea8cc883b3075c0ec8d2c8507016c02c828d050524e602d805905162c0a46accc71a56076c6a7484580ba015c1fc83b48f2f230423e89da8d7b10642384689942a11f44634655956a30e22c1c5590b9a17d4697879089f711f446b44a193b211ec46044838c06120a225c28d089607140e3444b8056048c5bf443b873611c2208c29103cd0fae14d8cd119f5083610680bf04590c4e14d8d4119f508fe1c58cdc84531714552419386ca2fe20b8c5170a7504ee1b28c94824f174c8b886a2805b16841154009801217244248009105e00b406bc47d10dd00b6004886b005a110406b81270a4621da093ce170f6a171c43886170c2a381c41d81e7024e21ec10987911ac221d2093c6f70d92335c2c282cd1a31035e004882f1c2e02fc06085c710e221cc2e784c90bee1e2c3a88b3300ea08a40ce89d308f60bdc031c4110019014656784e6805b00242e4882f1092002470b85c710e2030405f88510ba600b4434805109e613740ce80630f2621d2031c36d062e2bd432786b91be50146434844910de171c2e28d0f0a7500de0d08e96805b00242e388711c2e174c30b86150a5214dc43988771c0e20ec0f381b3171e21d2004c25f001100760bf8dc6801300dc70d8009003a00b403180d700a219a489082530b8e17142e4853b09e6049c52489591482265c2e982070bee13743c58789033a139436f89d31be6027c11f412789e630646f98bf481af0db41b78c8080c7002401b802d1c36171c2e2806306da14ec2798c1917ea37cc44c90e080c700dc70d8009003a014433787390cd2448403183d30b8e185c2e286150a7613cc06b8c11148e281c22581f9093e0c4a06bc5c70b8a06b40d78193031a29246318a4080c7002401b802d1c3600742e385c51c3a0144334911b224214ec2798063183a37cc5fc406389320d0460c800b035900b600e84410b4a16ac016806301fa10e4118804f07d619a41b3912b1716354464b4063875a035c1b38063009e2f4c59f80e58cd619dc2c14063875a02f42208109074216ac11880e508e2049c6e7804f0cd619bc33b86ab00c62ca40b88b4a81af0eb405e844102120e842d580510cd219ac88d867701ae08c40728471024e373c46640d781ae160c42240d7967e352c5a1402d805a035c1b7813b07d711042d285ab01fa10ec51d413b8882169430785c50b56131421a844281af386c00e802d009e19a46488367027500b6220801d0c1e185470c8045076a2c5c1f584c5005a28fc1b78bdb168e32bc0a580d687d703f4250836f00a219a433586732256448433b873507d62ddc680850f00de302c5ec8bec87d713cc28783eb1be630421f5c59507d62d3a250c4f318022d1c6128c5b07e337b46f9434f877e0fa209dd1212236171c2e2853b09e62e9c6a5834306820f2c00581ad184a0e846524037801200dc5828af11c36171c2e2853b09e600742208af515fa06340d686b90d7a1b0433b87390e3e04ec1a7836916220fc42ca8adc87e30f4c3078093080e0e9458682f50c9e026c57280fd09810d3e2e385c50a76143c58e8afd0c2e18542e48a47147629244ac8a41089616241a78e07093e2c44189c90b0d2a101a09dcb051612387424c403795e2386c00485c70b8a14ec2798af515fa06340d686b90d8219dc38f859515ba011401b8939161100de01b835f06c62c141d68b10806f171c24c8341160a0bc4195401d806200f457840098882128405e810904a630cc01b801d0012110430784c511aa00b6220865502762f6a004c35b01260dfc1c1802d007e0022016cb05179e30646288c7d0abe12d4644811718d100260168b0900a219ac344871100120c6a016c2f3074a0c6c5ce870f00a2446c6a58b0c803b02f422084a1006e14a4129810906b613ec3cb8383003a2f4c5e78b2515d900760498c3300960d6c2d485ad0b5604bc1f883a506262ba40af89e901620074015802d173a01445828b0d16122e646a5911b0e1d2e76334866b22361c445cc8c7d1a9631fa5cccd4506360bd46464ae997562ba45d78b25807e351476580508f2f12842208253006e14a427d835b07122c941d3879716222c3458484b1077e42346a5479780620144334911b1732352c64884b1077a1e5a5cccc8d193e12c469b4b2597a62bb401880510cd2446c6a583a717ad13ee22080bd021230cc025835b0c2e18541bd837f076235f41eb80e517322c945ce81e700d213ec4f44b9997c22f3c5768bdb007e19545cc4b9d825e04ec5748bb5177200c45ccc3c10f2d2c962e284410c1e13142e385c90276258c5448a811563381c48a413b895212c46574037894200dc09d484597a6352c5eb43479c0e225a09dc6170c2a2bb456e813b15e207bc57e81db112d00de05e84410942094c084835b006201443358677068e373c01b803106b601443358845013a030a1a3c0bd1866012c22085a50b56057c5ac89e9016210d41a483470b5216b41bd804906fe025c00e802a806f)) (q (ReplayFast.packedGroup 6 0x6aa0c4c1551b6505161bf8dae810f0f5c6d9846f1b59017e04c80270162366c0438b7100be36d40fa81f31b4e368c1348145031236ac6d9834b1b5a16441e391128313021c02f8db51b4a02c46cd81f51b4e07cc6d1826916e2026465e8189173a03f402a8d9d0cd219bc16e82010d5605cc23c811c8313021c02f8db51b420b640f98da300f236940fa8da721d208d40588d9b04d202cc14380db01e6367c0f281d51b0e217c16d82dd0dee06246ce42d9810e017c6da80b11b3607d46d381f31b4609a45b8808d0132009c35c8927223e288c8b94145810e017c6da8da103e6368c0c881f51b4e02340588d9b016a02cc5918b2109e614546d58a330d7e06b202fcda11b660f3c65e8b71053243e40a28dab00be0a9e00190d8828b2dc4043808d016a02cc0138b23164205141ad8510828b422c5b084f3006a12aa043c0871b5a0e0c05880b501d3009c08d4087897236d4010801b01b60e0c0478da10162366c04c80250792021c6d584ff01d236740a2839f131e30346d982a71b4503a65d48bb50abe32f2043c087070602d4059802716462c8407483590bca142c2e140e9810e187425c8db5079202c46cd841f1b660544237839f0e761272043c4b91b6a0f2406d80871b4e02c46cd80990ebe03a416c8db304ce054488985908ebf23cc6d584b91b6a0f2406d8383010e369c6d080b11b360264013835909e61d7a479c4b91b6a368427f80db010e369c6d080b11b3602641e2875f9b660544491839f046a303416c82670b2112e606d8383010e369c6d080b11b3602d404c8027004a36cc0a8811b1b5a0f1c601839f05321b4460690f90b22099c0e88da3131e43a427982350afe0b3c2c382db040636921c1c3831b460eec0588d9b097236ac1eb83db1b6636b46da815108de14f4343868113fd12e66d083831b460eec0588d9b097236d41ec8db31b5a054423788f289730eec0588d9b1b6613fc0a8898e8707021c6d38383048e2e621c1c3bb1b4202c46cd839f053245cc60690f922ce12e46da838307ae0f446d58daf09fe2ebc3af8cbc870702c46cd83bb073e303404c8025070527fe1dd83968973026401283d9070736cc6d682a789721642043c0b11b3602cc04c8025052a021c4ff8c0d07060f641538db29467053c04c802704d2263c511c11d078a118c5f28dac870702c46cd8027016602d44ff8c0d052a02640128db302360a9e6d6859104d20a9a1a5c383069527fe04380b11b36053c05a80b3004e19bc1cf8db316462c841e58dab0a2a2f846f742a78d4a368a043cdb50162366c0a78da113fe31241cf91730e76459c153841f010e36ac27f871b94b20d12043c41f0162366c0a780270036008406d84311b6636c430f85971b5e021c41342a78162366c0a78da118921a1c34080271b661c6c27f8dab1afa0d5434e8dad06f636bc23782a71b5127fe6da84f30e3702c46cd814f052a368405980250d4a368c624898e8d4b07446fb81ca8973099c0e8438387b2303a157c1571732091c6d341b18296288a06dccbd07060d6c06d8daf055e36ac6d0808b06de0dac6d88da90f0e28cc279841f086236cc6cc816303623c3c6d381611b350e0e06d8daf17b60e0c6d08143211632f21c1ccbd09e60abc6d5808b070612ae3c38da8870700d48c942af81b636bc1c18d9902b636741df81430df61cbc6d984ab055e32f21c1cbb901b636bc1c18d9d077e1c6c65e438381b636bc1df8da102b205746cd8db31b4e10a44ff4163879612e46d540db997a050c3528da702ba058c0b08d9d1b322e4c6d980db070636ac25c8b4b213a1d9c20f8231173f36a401a90d8969719bc3e9c92f1b3d12e61e783c71b6a2d2c6d643838d4a369c6d981631b32050c1e587d281b70d6c1c1837f1b5236ac01a84b901b51a963528da496970c2c0fb46a598c636640ad8d9d1b66050c045807705ba1a940b9849f169612a420383871b612d2e0a185870b2646446da8b4b0da11a966d98da102861a9435586fb13e20f2c2798b9f1b55318e6d082390f3e367a0cac19503a12e7e6d0814301160f1c6d6830b1afa2e7c0af8c0e893312646d4471d8862117a2b7c3870e390d2e1ed835883fb36d42c483c309e6023420f834b0ade36646d081b182a608e48b981fd124e001c0d8456f869a15ba624c3cf1b65226644c80528d4307546db86a10371288e1e08a2297c30d6c02a8cbc89fb001c0d640df820203f406f40e3877e0ef41e18dab1b5a36d42878d7c81bf039c06f80e309f91a761bf869c97b70f046d94bd9976a00cc0298669223644846d0818d175606ac6da823507b236cc6d68c031a9605540a8841f1b322d646cd4bd7879636ca5dcc4291b65255e0c88956976b0d9465e4baf8016017a5d5c3650abd2e9e1d08da8974b3cc46cf4b9f979a36625cec101197a0d9c6d84b998ede367435d8b71816228166cd81511b651dbe0a58db28adf0f0c1a88353083e10c42798db31b62187c0ab856f0b2e1cec3b7456b883e15ac6d98407079e187c0ab8b708a1b1434624490586f607da47ac7e9011d23be4778d7706ca411a477c35d06c2363a433c87910d2112443746b38f1a27f4359485f91de23d414b890490ab213442f8866909b213442a4995932a2812359c4c90a0d05960b286b2827704ec6564b4b879e1bea5a3c047019d213e0228e18909b) (ReplayFast.packedGroup 6 0x3672002ccbd01b6367c0c6800700f2017c0028669224206ac11a8bc11b4a1a846d180031b322d3486e814d1b35036665e8035009e32f202fcda1000636646d38153179a32f2001c0030cd200163e98cbc8007037c0018dab086236c46d08cbd00be0dbc6d7800507321aac06c405f81be000c6d58db3086236c465e84230d521ccc0028daf0782129c1f440058e82037c0018dab1b6610c46d88da5083e001c04a8d9d029612a41ac81731b5a0b6c16e8da7048e338430e849708c642aa001cda101be107c001866922364484002805f093a06b4005834080bf037c20f80030cd2446c0028da1000e448402f8daf012e0efc19e800b035608d435d4005800619a46d080df083e32f41b28daf093a038c6d94003997a017c06d800301da2e7402a40039b42037c20f82351b6632f400383cb01de052c6ce8ba9176a1264001800510a61b02077ccbd028a12744f98dae81c70f2c88d8007197a0d0c1b28ba9084a1bea06fc05f01b6037a003c007055e36ca043c30306a1001e0b18daf01ea32f40038da9006a0dac5b0400781ea03bc6d5830322e604a46d1805b02c636bc0778dab009a369406d82d9000e0d4c5ca808f06a2369c0f981fc800f0b6449380f501de36ac6d0800701c60d52003cda501ea36840778dab07ae36b4888911f1b66300c36881631b5e0f6c6da858904060b6c04681291b46036c20f81bf1b4e0bc430e82d715de08d4133827b0356366c003808702390bc620f8da501ea03bc6d586870e7e058c6d783db1b6a16244fc81d31b6602340948da316462c842cb8db1085610bc70841bf9b4a03d40778dab07ae36b4343873f1b66300c36881631b5e0f6c6da858904060b6c30f91910b2e126c6ce8db1093e041c677412982c636bc07a80ef1b5636946d08cbd01b606444c7829922e613cc844873d0eda348c6d4830305b22c5c6f783531b5a36d4046853d0b1204a40df856d05b60a6c3428da685b332f41ad842282c7058c0778dab197a0de427990831b5200d416c87170e4d0b6619680ef1b560f4c1bc84f306a60bc416c8dad1b6a036c026841d079a2e546d1853d01ea0e521bcc2d91b5a36d40778dab07a6036c026841d079a2e546d1853d1b42064407a805f22ae1ae449590d1037e099c1cb846302260de220ec41d197a03d40778dab09e6420c5cf441d81ea2e946d042a7854e1a3a1e6cda702ae36ca196c0ef06fe36aa16cc0ef1b560b640778dab09e60dfc6da832d1b4e03bc6d5885d1b420c2c1e98cbd13e21cec2b5432d81de36ac18583d301ea013465e8da101b62e546d1837f0d3a2c5c27983a122ae263c6d49121006a19a4029836d1b6210c428542d986fe2c5a0c4c50f17a903d66d983c1079e11746d740ef80be036c0c4806f079a0b6420f80df81de037c07a41899b420cb46d7849d197a017c06d841d06ce36c42558515046a06246cc80ed01fe10946d94189831212aa28acda1065a36bc24e8cbd035e448433486c10e3e12ac20e83671b62017c06d804f000a1dbc1a28d9d083e12e4285c1891b3112e607f80ee895736841968daf093a017c06d83cd05b2107c07a82351245127627f845c85b30b641e2849d1b590b661968daf1b420b6422e449d865a36bc65e849d06c22e9a24ec32d1b5e368465e855f08b90f361968daf079a11760b18db4879b36846cc83cd17720b62196c32d1b4232f406d8bab08ba0d941df8db5093a368c02d81f3011e012c6cc8189184512766d08cbd175636d4196845d093a369c0fa84ab031236643bd8059140912ae1df8c7b197912766d08191077e32f41b28c23197a0d946d0849d035644845fb449d82a6366411a8b98855f0abc0aa8d9889330d940294479834a1ad4338445d9b56367c5ec8cbc884b052c6ce44238eda01521ccc36706da36ac8418da886eb040407780ed085a10cc4e841639b4236941ba8d9d0b26036c65e8d9f031a058c6d8879f125e08d4334866f1782448435581ad084a0e642798da70d4236cc6d18359090236b20b1c3751b3a36cc0b184230ee63662211c59307aa017c06d8b231642040407680ef084609142168da30a1a1172212c1f51b4e0e660a482dd095a05ca1bac4791b62164c1ea8375084a368c33483991b4111e604a859307aa15ba212ccbd07aa109402980331b3d10961b683671b5236ac28787868733017c890915721d213cc11a86bb1b3208e45638da686eb32f404a859307aa036c02d81f31a3214fc026803b1b3236ac1ba8db1084a01541cc8d4b1b5a120427983a10931108e02f80db01da36cc11a816302962aaa1c1c30312090de63748d9a86b3052c601434b85ba05ca0b1c3cb1b560dfc0b140d989e627c202fc0d91b562f5c02f8db285b313fc0a2405f80be36640aa80d91b5610a41a5428787960516343871f0e3503666d0805f1b32062406c814501c713cc5d240d9997a038c03783bb028a13cc02f8d990132009c02a835b06a2107c14380d881c701bc02f8d99013219a489580d9083e0b640718dae85b3009c1dd809900de017c6cc86692256036420f837f06a1051601382d906a605146d9805f1b3205541e0802705b20d6420f805f1b320d2e04c893685b3017c6cc8099077636cc0aa893707a636bc02f8d99077636cc0aa86fb0cd2009c20f842306aa36c41bc8da91a4632f2143d09d13e23682001c0530006))) (q (q (ReplayFast.packedGroup 6 0x21b21ebc451009a0a44146882f10920f5c14a86f708f629fa1ebc86d10f221640888d3f0dde15a42fd40b7851e2182026c28f016e0134430430f8c2e183430986191ba213040ac8082809b0a34026861308a61dd205bc0b7009a0f5c229844105220a34147830f01a2042c424887b09c2216205bc741051a01341eb84530522113c20180d113d2273414784130c2e18341328aff0ee20134229829108260a3406889e9139a2bfc185861301962ab405b821f0ebe0e941d0804887af184c1468775009b1d04147828d05220134187876d07ae11f407188c1092e231a1ebc47d115101361488963051a276c02685ef051e1d04146830f0eda285454489a513060344085877c809b104c2398413051a27a421f8439070201320bac5cf0d6501360ba841308e20a344f4843f06160f5c02684390882042c147830f155a0a4430b860d0a22081410f842f0bf61e2c22e842b0f2e1384344442b88820a3c146830f085617ec3c586ed158206cc03581e488bb1bb43bd845d129634344a9442f8e82038a215c9f708fa23120bac28f051a0c3c20989e9087211040858741052205d44b9842b12ea25043c3894a88570a3c146830f052222bc148828d051e11720bac28f051a1d04187844102ea2a2421589f7144e27046a190bb20d910ae3cb84e10f0e26420bac30f08c6107c23e8175118622ec46488e5085e10aa0bac47d0fa6174c2fc878b0dda05d44628d43119505d623e917702ea22fa3e9c8b1117a138445947cf852e09b222ec47d114a1174453477b915e25d2187c61301a2179c317830f0ef51e764fd88a88f032d0c344476d93da23823a0c28d0a721d042f18527194d144e50c856314351386410873c861f17bc20986170c26122c068862f0eda0b2c166878108e20f644f48311024a2bfc012830f0a261384296857e8d530f3c35447878bb217e43c580d10dda34f2215c297041e10ac2be47758d7a273425e83f90ee91e0620980d10bce27a421c477b82c20d0a342c685110d1dd620980d113d210da3b7c12f19f51db620980d10bce18bc425816116691d9e3a08ca68ebf03444c284c28e8327a4068473d853634fa0cac5b50b5a16ec2e081948e77174c2e689b68b2f02542cb45158baa145235ec39d0d791cce2a78af289730f1487f41af8aa606ba03fc15b097101f603e807e8e5b152c6f4465b87b2196a392c12f1a8d1c6e30e8a38866717cc19947178a9a20a220ec63908391ba61e18cba8da317442a246bf8c0a32c2199c5cd066512ae25588788d6b191c6c546a98cbe3402118c85d04620ed2350c14d1b7908e611c88ef06ce0d8c1af8d74847308e4350836d06d235fa350d04106de35c211cc23920851a7631f84bc8d1b153c1fc832507611a1e321888c8d0b208c43246838b8e319a338cbc50bed18ce2ae82d28ad70d742b546258aba1754256461f852e09b40978bba8b2f0f5406c45918dee0364364458f8ada0ffc2a586430aef05e40be8adf0b3115be02280908adb190c4dc456b8992140a11cc23920a5157e562811111c914fe29f8ad10ac62b5229fc5590aba2b32295cad315b6155c56c4515899e158c282450b89921eec27ecd650c9912b63ba858a83fb15740fe44ab90d2111c43544a9808e0caa253c55d0d623594282449d821e140a224c47b12190b8e17184490a72242a171c49d0892247c48582e3124214a448c84558aba2ce21a4c47d112d0b8e24f879d123e0b8c484863b160e179c224890b0882161c1d78781091618bc1a48ac685c7247c58385e7093a115447885d30bee1e443ca86630e1216342c78555096212a41714455888220ec48f8b070892242c24f879d0f021152252c20f13a5127624e825f10751276224890b0a72247c29489190b9e14cc48b883b160e1104484849d1242129425385550f1a1e2436f825b04a623ac4788207219202f4255816705ba312c08444ab8bce2b2c254c2950c65129e2e78bbd0b15129626485cf08820f7c2c480750f1a0c543c883890e8e14aa24ec55d093a129c674449d965e29743bc44498892247c131883a8933149c4ef402d83421d4436e802d09d1117614d90c50e921e54252845c892f0a6c2e6842f0c4a1d243d384ad08bb1c2467d442b98761e843d386dd0dda1c242158210885f1294068810b062510ae67d89771a191096323863f04c910762f285770c55000e1e4800287b70c341a843cd802a0094064439980f224ca1cbc04702710de63238cb886b3179431743438d0618ba1a0c1b517050cb6057881685e3150c620826a85d716942d7872c85b3152c57d42d78d46430440942af8c26388213dc55302c509a62a981e503de0a343f183b48487059c6ed423991de0dac6c041fd8992324a0dfc10b04d211dc1c58a02835f18140b1c5c91a3504a62ab858a823b154427840f59bea45dc0dd8725023103be0da8df481c71f3c46f40df8782036e0ab86fa81b307d45f14007909a215414f82a510ad001611c868d220e06ba001c2f517450006003800500022f6c5d44001800a001c04b80d91b5a36745eb8dab000636646d080010cd244ac890837f10ba2c5c20f84f309fa1d9a06cc3c71b6500066ce8da10006366465e8007012e00145eb8dab009e03641bf80011b52420c11884f3083e27c484e876680bf085412140059b42017c0018d99197a367c00282eb0ee6) (ReplayFast.packedGroup 6 0x15dc3bac47d147d15de007854b0c6e313c1ff85710d0e15b43ba857708bd1dd62f387668dcb2b9c5be4243848611722e5c5ff0b15090e12181150bc21bac22c88688487090c524447f8aa6428a121ca470486117651f847d1199090e0078a41022a18e462782430d6a1dec23f83f308ba377415e87770ef216cc2e585e70c621d8c2b484710aaa17d41c58cdd19c911fe15d86391a3e1dd425e445d801e1ad431c83df07e6162c15e8c6a848718e408a89d5140e11fc12184410dd613042f4816708ba265a23fc5cb0ba22df43458a3b0aaa0a542098dcd1489090e0078c4f093e118c2fa878b0f2a1bb43848201132e17a45be868b052a07d41668cc30486347a100c20f0f9e0a5c33286e505c202840998119040211fa11fc555047d1dee00785e5083a377205cc0b908e91dd60bf86d68ee311ec51e474183a237840f8862c82c718dc30181628e7f0e2c39642238aa6207a08aca3d08f62332089c113022a439a070c4c900a102ee11180e101751cee3bb8bee8e5318e436b842a8dd7003c627840316f91b660be8d1e8a4b15242d285b3051211c429284828daf117c2f386b381a23414653449d8a9e0ee2247c4cf0e510cf6179848e801f003c12f87b48213155c5f740cf8afe18aa031c3bf0679003e00787b480970e8c238403b815211ac031400f84a6003a00dc5cf0aae19c2007c03b0fea096c00d800f019e098c12d86b30a6e1f843f5804b0212115c3e2849d02da2002359c1670a6e1f843e2825b04c6127640785d30fb6081c3f5880b024e2b2c2fb90c9053a1e2c3c880bf01821d8c3a385330a5220244028807193a155c267819d09391a9e14b82e08ab7356c7198d6282c715340b1425189922f420afc9e901622d640af825084fb170c13e81c887c7156c1f1858a80b3016435346a98c1e12f213fc28d04fd1a862e8873a8d33102c50946918c0a1a4234bc6391a391a462e1866188361064015465f85aa10e2201c639080517e65a384f08abf17dc3c587630ce207542a1453f8b9e155c29587371b0e19c2295c5cf171d025e0be8096893710142cc4495820a032a0ddc191037511be6798d09028e33c205dc123083602ea13cc16104f22cd21f5c0770116101a1ebd0cd157a2e0a1d5c44712210d4e209843886430c8467c430d8a7e14aa184c3090d6102161da808507610abe661808f02fa130a136c5550fe506f62f4868a82230b2c68e40eb87b6145a05bc2970dd61f3a038c5e706062eb41a9406782ba380a026c067009a1e62033c04d083e0a44146828f093e019c22081bd01d60abc03880b7052e11bc18683ab0bf21bb4136811111a60a5c22085f90dda09b41eb846715d10f5e220861307ad0eae309844109360c3447086130882126c2e98297092a3162088c20f0ba61b94088812f07d62ba43548c2e861b184c220849b061a2aa41eb831315d20eac23388e288df01c40de80b7052e083c309828f051a019c22080eb09360abc026841f052211bc186822d0db641c436f84f704da157c2ec8ab5130e15f457b83cf19ed11be03881bd016e184c033844108dd17e630984e18e060f5c170446f852e0f5c565415187ae1982038c1bd052203ac146828f009a019c0a886130882126c0388613088213040b3846f116e268c08883128937179c3178585092f05741a144958dda09b40888a7e855f019c220828f0c2e183430982ae88df24fc23d88a288bb0a5c565442f8c2612f21f0c05703c90eae0888a7c861f0b843eb821281d7094c2f7806708820a3c30984c1085603ac0ae8d6b04950c364b8847b11590abe25e85e305aa10f46b582ae85ab130407e815b08550abe186837f0a4e209a0dec28f009a284c1478992816f013414684a080cf02dc229861300ce12f20a8c98108f622c2038c9bd08f622f2033c0b704a602dc229828d009a01c487680671e6e127c20f828f0c261e3c79d815119fa040c07e8f49087a289471a8eb1215634047a38a31078e45ca0a8c41f03a60544792810301fa38d47588d1321c243ac3e54151829207ea038c453055d019e05b861308a638845d884c11ba2042c24f804d083e0a3414786170c1a0eac1878d6b087a424c0de83d3215641747858ca102a21a847ff86970d3243e439f878f046a2abc21782d503ea3f7c033807120be0f842b1849a885f1b241c7c37f03ed0c3e0738c33022e1b2416841bd883e06f478a8151061d06f620f8bb1087a0f4c650845d009a074c0a686a10d221a6484e892b0e7e10bc237839f07920e3c83281bd0b2e04443e6446f9e1e0f2483287ff0b2d11768028ee302a211bc1e3865f0d410eae05b861308a6130424f804d083e0eac81e815101fa3bc421e86a121561a6481a873f085f11bc1e384948757053c05b861308a6130424f804d083e03f421e83ab061e42ac7858d891c9e3f7a1d5cf151b2a393c7f4430f88de0f1c63a41fb83f61b5c0b940b78522032c217882f016e107c146828f0c260c3c25e84c10856056c0ae849708ba3bc41d580a10d420e940f083ad213a40d47f98f9f2052063c6a9445d851e0a3405b842f0c261304215815b02ba35ac30e845c892f35ac30e8f3b08bb001c2f7824a885f02dc1478613098210ac0ae8e0310f510ae6e886d8880718bc66b85970b090f5e0b384c0816f20bc1eb80b708a20a44026828d109221e442c84e10222)) (q (ReplayFast.packedGroup 6 0x22404681f1015e17ac10c823303d20324196802717fe144421f42198bd616fc1d98218815f154c12682910b9202bc24187da841f01ac0f740af8be609342a981ed0afa0a4447f81ef042e06cc0e8808d00d617cc25586a10bea1e2c376845f0aa60a442e082330192009c057832b06a208e41d28471094222e46948df5041e28ac34c8a348b83081410c86bd000e09ac25042798b8209e423945178d4221dc43d885110ea23144304497842635843c8426d8a3a148c12d826c87b714a422f426d90ee093413643ab8756292a1d9c34d0a2d0eae2238a7084db096c1368259107621d443d886110a207e42e688c884db0934136439791a211ec531426d84b2096c29483b304da0eac20e82150bca0a2c31c8b651272206c30185c907b601642f987e108be0e5c11c43ab84b60eac2e885d310fa26ca1d5c3ab00b217d43c886630d1221bc23e83e720d2225a1d5c5f3088509b61d985e50a5224fc31c83ab04da26ac45c8b7d092e1a2c1a1855507be05842c584750eee0e2c376876319ba23ca45cc9a308f622da136c5d30bea1e443318b7d04da125a34cc5f50f16132c34c89d2875718e402c84471342174c6718e0f075521f623e88b88f1f224423d88fc8a1b1e5438487910cc6382a21bc83108f621f21d9c25b04b2179429486030f1e10dc1cb841d0516085431c881b127217945b286c90c0617243f084c30f8a0ecc3df84130a190e5e10a85c9072e017a21bc5f3086e1e623c7c93f0c721bdc3c7816101a20cc249fc4f30fb520ae14d872288db083c33d81b504e211b450947cd8ba617d43c587631936132c3918cd91be20a946c342c985920b1c3e6481b85920d6234cc6991421125e31c8d1f092e1a2a3edc8bb0f321a243cb85d308c60a5c10785f715961e2c3c486ed0dbe419c3e787db1a6904ce45e87cf103604cc41548e3836637ea1fecbbb07fa0a544718a94856f156415b49379546279c510867b12411846308861303cd24ce2b182b68487090c51049238c8e05fc667490d8bca1baa482c6f7158e1b223edd1570482053409980a11b7e1ae22c0c3d50b01047e14680270026071c3ed81c3023e023a47acdc11b96276478d48f393ba23be4d38a8f122e19ec50b48e58b9e2392042c3d9010923b610a8b44848724244e580ef1435085e10b824291cb17442e989b490bf217c54148e38c720d6213cc2790d15234e4b488ed129a03bc4bc48cb8b8e153c24148c9853e336c6fe8b26918b0a7c59348c38dee1ad415e48bb934a11f445b4749853e22ec3a448bf888e299a45ec1b5100519c6303867108b922ee83687950e120adc1e783fd19b6052c4fc44bf8ee212fa459c5e9103d1cae16585750e5522c63308470915f35f41d848ad84362d12453cd9304dd22361f984c2910f1dc4261486d8bd22196166862e90bf11f446c42c395ae2a02160c2c10586023a42bc3d307b52156543847d11b9214e0be80d8880718e420148279a0e092a27dc4fb15011f563ea88129047181c3384775865a29ca2bec8270dde15f4520890b0f8225622beca4700b21bbc411879114821dd42be82890aa63584522482784b215f64cb88530dde174c10987890f2a41c436f8709104e2154506895b053e204c2be8ac315ee0b7c1e7815513f1215650382130f121b7c83885d3053e204c2be84f5164e0c3c1e789690296049c7988b84904f29544138a088893112444a485384b621a2413c29f05a6156452947758ad22922217c3ff085d15a62b48827119a1dd4426c4410d0d209e377899713aa43143c586ed22ee042c2e982a514820454068847508e6217420485b30b7a129483b84c90996295a21bc0d1082610dc4e6477d8716273221bc4611a0a10f421b834d162d15a6524856900b227545258997119a2564152877d026e1f9a2b4ca49022a016452585cd13aa265c52388cd054a15a441386f30f4e2c9c5224827919a37d423e8a3f0c8e29140d781b5121515a64cb82a5140e2b2c099856922ed1bbe02c8a4a8ad31bbc2b488238bee084c2e9899e88db11b455c48218fd6166240fcde30c591d0e3a7874318c1205e31c8abb0855100e201862a901f15545be480b916a11ec4cc40f382b603ca3b8c07b0116060a394cc7105791a5e2bf86308ae30b2c34b43cd8bc2100c33e40eb8b7a1704075405980b20abe12f886884870f34119405980b214d4157405988ba090c15787f7119a1dc431b8abb0ae224d42c78728801f003c02c4691801e1a42330c00f0cc1100e00784028b23003c2c84597801e165a2c7c00f0b1d0cb6007832c84eb003c13a40d9801e0362404c00f11e9112e007844a900f003c67a4805801e2baa400c00f1bb91ffe0078d18838f003c0e342bd801e0af23fac00f1a2d1fce0078d568fd7003c56f4305801e0c123f1c00f1a150ad600782b48433003c10c47e1801e330a10fc00f043d088600782208fb7003c5bf47d7801e32823e9c00f17291f360078bca8f8b003c528408f801e023a015c00f00551ed616286f68ce30a2c2e482d8855f11745238a4104860abc1318868855f003c4668639140e1fdc524867112b2381c485828d0f6a11ec51e8abb159e41ec2d685a508762d9415747b58c7224d41324671949218e42e48acf148a24d4485899703f2174c00d867114861e1e2aa88108aef154c2414243848614d408a8243119a) (q (ReplayFast.packedGroup 6 0x1d1c0ce810f0d9603ac04f840b0ca61c9c1218a1d08961f3449287871441090e2a986430e5a0ffc11f41af8ba617dc3c586dd08d5058e1ad85d30bee1e2c06b8951021f174c3c985f70f161d4461580410996081c0ce89d31422027c20690b081af1fe44a8401790ea214400b84410ba6035c43085f70f161e24838883b0dda19ec4178859066211f443788170d0e043a06bc1af0522172400b844101ae21842e985f70f1241c43438162835f005c06b88611092174c2fb878920e21e2c37684410be61edc04888710b8e154429984ab009a0a0c694810f01922162048c5d30bee1e2c36e90bd024e00f410384cb0f26067404889d3041a11ec17b8657001a197438a84470635035e06b882e82c715dc087c87b118a21da048c03d0bee1e2c2658793033a274c04f82f70d9e2e5a042c29b12f9020611b813d217900ee6dc8de4802f00ec4d580170a3a00ec0408162802f00ec04080850122005c08785fb0f22198c4d488f1021226b2087c03b131902462fd878b108e269c01688f0810314bc01d80850102190c08781af0bf61e2c3a889a71172208c1ff8c390ebe0c542b68013012209b20d7c03b0266021601d80850772005c0b1c10f135226b424788b8810b0ee4040803b0c8606bc45c4081917600ee43a85d3021e00ec1dc8017010217d43c8866302c6090c0428877056e11b2121c1630ba602042fa878920e21e2c3b186ed0772005c01d810f010a113c145824282c702041dc80170076043c2f98551075e058c43b82b7153a0c441eb43af83a6174c04085f50f1241c43c886630772005c01d810f0be6058c1d74085810a126c364890507aa1dc468f449b90be1e64247c77d09a9021642a86c9120a153c03d83d50109058e026851d0aa2171c241853302c511b64908109153911a655389331531090e510824311da2862227c909143a28641a089ca875f288450e8a1919b21c8c5b182a9066f357409441b78a3a2862040c52f0075017e2f9853a8077043c23485c9002e00ec02f906d0f161e4437686630102245c4778a8d13ba24cc084860705162a5419b8a908103043c23480170076017c83687950e121e44331878b0ec6174c2f98c9b010206dc1d7848f20da1e2c376844f126621ca227c823126d0ebe42f89330ed906de0b186f70d920a542aa82df18c2075441d416388c21e641d78b171399020683687910cc6126a02fca171432174c2fa878b0b92017c1338607051614fc50e82d90d11017e3b186ed1212272c0da8ab90efa11b201dc469002e174c087841f0a2241b43c587910ea21d1c33188710996326c32a8081008206dc075803b02c6017c43b82b7023e2a7202fc29103a6161c2a681ef0e92279c035860700bd058e14885c902c615dc2894081a0da1e441488017021e14dc289844f010221dc2a982b70e9a34ba289c85510be154c266451188d2005c2e98a171432231c2fa878b0f221d443a38663187214445038513023e2872289c5530522172469785550a26288430186370d861662288c78b0ea230ac61c80410f22198c50c835b0a6e287426a812908f617fa0dbca4312661bba040c2830102241201dd06d0f161bb42e987cf100606dc01d84a488d3174c08785f50f161b74234846b10e2174c2fa878b0ec61bb436e8751083e30e4615884909cf1dac208446b942e24243b5895088d3043c430887103a6174c2fa878b0ec61bb436e8751083e30e461588490823010426590bd033a1b2c17b809f0cb2195c844865d08d211ac55c87cf0371043e0878874862306cc208410f821e21420f4c997134226a43d789ac826724f44d38e0711e1043e430906d0f22198c1dc8017091e14bc43081e90772005c836878b0dda174c08781330622139c479882309f5139e2f9845f0caa0c54343854b0b921e5c3cc860705161b0c11c8cf906a90c46338831083d30ee4430906d0f161bb42f9810f08be0a442a68d2903de1e6c035805f8b920a4416c87970f3207a402f4427899e04242ab890b0a8a2442087c8610772005c47285f50f22198c08789a90a6e26b4084852b084e23c2087c10f10d513362ab8d2e821f218483687910cc6043c24dc0170a6e123e4398877021214ac41d8427836623fa087c52910c241b43c887470f161d8c36e85d30a6e21cc43b8849099e155c64e82070d4642f436585050a06063401e840f084e043c14e86648897286450e8215140d0ee62f982648767133c33f433b899e159419d850286a304f411b423f847e1662196c2d10259047e2ab856b02510086010811e862317cc2b442838bce100a13dc643093501c60388cde823716f408d42798b6a09e2136c3ff197d08ce2f38bac843318e4436411b8622046a10bc2830895071e5b681c6842b176c24740eb862e133427340c98c862afa057c5b301d5005e12d852304da02bc064801683db154c34a40c98522154c2e4848300be1e640f681e8802f09b41488217015e017c12c824d0a3a17cc10c85eb0aa6085449c86070522172413d86490466032400b806b008e2092064c5eb0c0e03243ba8027015a02ac58f808b0f7e424c22781e309520ec2119c5530c0e104c06881e90b86341403580472126078c1dc42198d4217dc3c490710a2d07b62a9820e83d337ac06440af84b214a4291826d049a0a4428e85c909e6154c0f688ff03de085c0e88de100d6) (ReplayFast.packedGroup 6 0x118c22b899701d624f445b819d041a090c00689ad03d21a0449285550ab220444d8407d8712154c29488ae80e722ec024c01704b601cc02485d312d217dc10390c90f2a1c2403e80911236236c1a88a9e812314bc1368073009225a45478e071235020615286b080e709b4039407d8092286a039c04912d2081c2e98a1b0bee43243c586ed150a236c03989e1026e1f3a039c969040e174c8648553051a174c2fb87950e1204f464c8acb15460a5424185a50d15012600b8049021e035c03e807308a6096c2e985f70f2a1c243c490710f161b740488bf3035e030c490808112dd024620f88dd101a0a0c0944073802e096c00b8049012201f406b85d3021e17dc3ca870900e608fc0b640738ba617dc3c490710f161d8c36e885517e61e743cc8073217a02f405d80a1042e2a2a050c7990826153c2f389cd16ba0e2c1ce8c9d0056217c19480a48123005c024810f01ae01f412d81270ba617dc3c4907101422fcc22981af018602444b741af8bce0a0c31c850d0fa10286548896b1c0e247203ec01704b6005c024807d009a035c08780a11196174c2fb878920e21e2c3b1841f018604a45f9847b14fe27341c58c9d0a3a2a72094c5d30bee1e2436f90710f161b74553896b053e0c3c4098af7041a159c24840a18aa6013405085c70ba617dc3c587630dba17cc42a879d0f3201cc56790bd0826192405e85e7139a02ec5ae838b073a3274015812910bd01f600b825b0aa6012402680d70ba6043c2fb8791083e005c093845300fa06bc048896512d635844b740918ba617dc3ca87090f161b7485e828b027a024464c8a9480fb154c02684830dee01f4141416d912e245447d816d0d4d08fe2e985f70f161bb433d8796842f293423e88e081af14bc06b41af8ba617dc3c486df20e21e2c36e88a911c242f414f830f102626fc57b40d7802e012406b801704b6043c093c79d09f6024414e410f802e096c0248017024e043c34481af08a614cc24f841f0fda0a0c10b410f8092049c0878689009a232c24f841f0a66085e2e985f70f1241c43c88663118e28745108a070c422c9c1f182a908f631d2094c4d70e09043e0248127002e1a242298553009a174c2fb8791142e1e4c18a8c130506043c50b41278092005c34480d788a61a1a061c8dd17e62382024c01704b60122050c5d30bee1e2c3768d290f2d01865db8ab88093012403080c30a5e028406ac959088e257a050c51b0141030e03080490ba6035c2fb87950e121e24838878b0dda1b7400b90bd01aa049c29980c317e60eac4658129026e04f43e78201046e0a34673420193aa111c4eb412991a2111c46641278882153c3218d5518a60ffc296817902fa1f5441083aa81ab17cc2998442818729b42238a4680c30124030852f0a3a02862e985f70f221d1c4af896b12ce0854299895880c3012409480d7002e030c05082010a3a174c2fb878b0dba42f43ca87090f22198c030842711b20d4448c40618ba617dc3c586dd217a049c01e87890dbe081c3c8874711ba29b454c891d041a035419d806103361034873420188ae146c192868d07f2058a050c5330a3a138c2e985f70f221d1c050828d119611a415b8a9d1496085453840a18ba617dc3c586dd217a1e443a386ed0142187c4f189df13aa08544eb40a181422302094c0c30092174c2fb87910cc61d1c42a851d0a66217c22e8129042a0f9c532416588fa2992061c52f0091028609385d30bee1e2c36e90bd007a081c3c486df0dda22f414b87cf10060904050818f034a0594061404981ae080402485d30bee085c220878920e2257c223895907f208fc4b58bf319ae25ba11fc84d042f257c22289628093110404882c3047e174c2fb878b0dba42f405e87950e121bb446b83f906222a441c9847b027a04dc2a98a7515961f3c190829513ba085c035832700910c461fc8643097908fe45f8a408403035c00b8311051625942e985f70f16195418a823f093e174c2fb87950e121e44331878b0dda22a44b5847b056e08044b789490c720c6c47581090a1a17944b3431b8aa60a3442d8d2f0b4a2f1a11fc7630c860ffc2a5823f0e590a2e24f828b0ba617dc3c586dd217a1e54384837306362a441c9c8d706a2245a18dc5d30bee1e2483887c70c860ffc2a5831a86e7174c24f828b0bee1e2c36e90bd06e62a4415b849f0ba617dc3ca87090f161bb446b8a9508f604f453a82011bb609e41fe89dd052a09fc54681b307ad0dce2a985d30bee1e2483887c70c860ffc18dc7d50b1e2a52145c5d30bee1e2c36e90bd024e00f43ca87090ec61bb42658655051630fc0ce86cb041a11ec208840d0402194c3638727037231841c98ab886231e7406b84fb053b049c2e985f70f161b7485e803d0f121b7c10387950e121e4439087630dda132c32a828b187e0674365847d041a11ec09e8411081a2454100881501aa192c32985530f2e19a438786c70e4e0a3469790e1063606e4374837309722ae2145c5d31936195402085f70f161d8c26586ed0dba42f40ce86cb09ce1034207871881ab0a7406a824081af0a2c06b85330a3a174c2fb87910e8e112c508428b8a5e035e06b826d84b6005a0b1cd7d0711043e50e8d611441035e34485d30bee1e2c50b80d7035e058c508895119c6174c3c985f70f161d446158041062a1d8c26587910cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x154c14780bf01aa07fc135847d13b6079c0d985d31c3e17dc09b8c1b0f1509ae10385d3051e154c47088c10c7617dc0f3878b0f2206cc23f86ed1a5e09ac2d28c8a83ff02fc45d40d58f3a02fe04f855301ae0bac06a81ff05060a7413d8207191e06740d185d30c8e0a3c2658e1f0bee1e4c05f878b0f221e244e987470cc61b7c17b90b10cb243e41a38d2f023e15546f98b030c590a76061825f10f50a0e12f885083ff027c175828f0aa6035c06188b70ba623842fb8791101e34ba06ac09f051e191c83d82eb0aa60fdc623812908761ad4400409f81ae027c06a80a18142381c28640a18142081c61b889681ab1e7404fcc7101ae132c2718647053a03540ff8e07050617ec637825d0f161e440d1819d0ea21d1c35a877b11e21c4c3658c39123a08cc17b809f122242c410a891881ab0a743238c7101ae132c27181ff01aa17ec094878b0ec61ad43bd82bf01720e2c1cd8541057a31aa0ffcc71053a0ffc0ff8510853b030c13bc27712dd09ee2a98c470ada0a7413d43f7818625ba141c44105060fdc4918ce681ab110414183f71246035213bce07124107fe14e8d1e8187093406b80c3051e084c3c885531ac207fc273834683ff126c06b80c3051e084c3c885531ac21e2c37686dd03fe278c4b589ad22ee04dc10841ff84261e2c06b80c3051e154c3b187910b3607fc69781b30aaa2ae413b838b0f320a3c30287850d85126e10980d701860a3c3c885531ac2137c273849b10a9139e303828f0aa6310c2cd87171a5e070c034855504ee0fd436182b50b5a3564007828089bf030c14782130f22154c06b8d610f161bb445b88dd0b3606cc6fa88c08937035c061828f04261e442a98d6103fe0d1e12f887683ff0a3c2a983ff0935035e12f88748187093416d81ff01860d1c13380d709ce084c3c587511856132c3b184df1239139e48d80d783fe084c3c587510f8225a42658c2b01ae25aa1a3c2130f1241c43c586ed0dba17341a3891b09ce23c41529177164e04dc6c844e784261e2c3a88c2b09961d8c48188e70f8637c40ce87e4868f084c3c586ed0ea218743e08969099630ac06b88d31289030e16d81ff068e099c12682130f161d8c3a880c3113a227c2658c2b09bf1f0c6c38df08187084c3c587510b9a1f044b488ab0996030c6154347849a084c3c490710b9a137c27382a50a262274593889e83ff09340ff834708fa2ac43ce434783fe0d1c3ce451384261e2c37687c112d203bc45141ff8a960ffc289855503fd144e1ff854b04261e2c08789690ada381c0bf88408a230ffc500450d88fa2452273c8910f82229226fc88f0f82228a26ac78b0f2a1b7437687090091105e4a88e07121103b620b80ec895b381c12e43f7907621c4703884884f7310c2a6864704ee09ec1fb82bd0c61066626f819882370f6408d427d928609f224dc2770aaa34ba24bc5cb19b90c1618288b08923086c4138280891f17bc3b3448b81fe130a0afc15f1c291226176861a88d706cc295429d82f60a72234c63b05720bbc84f857b0f89113e5c68b7883f70b740fd4417882e179c676884a88970e1422d4445953229b419a8a4686e306341b8443f8202122221cc6431bf10b362f482cd103d109e3f082cb0d1510463a18c2a8467179c209848b0c5e07d42bf823307b2384a1a4c34912290ff631c8d1f020e12f215fc63b0112022c15f8696817b313c05e43e790be155c54243e38656304a12cc7e107690936126825887af115c29d43b98cea15fa1d7c2e312590e765378a9b066a29221c9c45708050c1e5f5862e85f70c1c17d437387b202e21a9c3f90a750cee2c5832787be043a12ec89708f6244a12dc1bd0432049c1658ab70171058e0b183b083c7376c4e2404b8096078a12cc25b04ba0964190c01710f10c46021856085530c8418882a8864b30e47738888864340946b3836720510c6e00b87c886230db41af8d68861f0c3c3d887b8861f2a9c3a68aa286032a942ac8aa885fb005c07142c38c7e130215bd0391ade0d9481742a99ade0d8481741e988720e0421f413191aa3b5c1b08dc9000207a40988e2c83d339041b08e42835f07a40d7429d83021faa145cd491fae0d947f2418580f202240c24275806200bc00041e9860207a2136c6310be1090e2ac84ac847f2f5433e42178a6201620f4c7b314c106be17e8a5e81cf17bc22980e706a5065e2f486ea82db27f42fb4133899e158c3d584210a0501f61fc807c8253258445441278bd22df2087c7510ec630e46048cdc81af1734061c5590abd02f610c841d0ae21f8436c808e81771af410f408596ea09d4403407380b22572024c73d0ede084200bc0491356012400b8073010a02ec22988b9139a065c1c58283136214742e68c590ec609bc4d440bb8092021405d85330a3a07a205dc049010a01cc00b80a50a5a14644d089b11352265c26785630da10296629858e810b005c12d8085012301244d34085802e0124039808508a622e434381970506024409940a19c0e223a048c553009a26c424b89ac810b01240998049010a17444d04085809201cc4c685f70f261e2c3c88789062a1d8c83880910aa626c412189ad1ac22c9c14680848123005c0248073117202442a98793062a304c31c858f121a12f41fc81e8812317dc3c587630f22198c36e8751099641fc3c98041062a) (ReplayFast.packedGroup 6 0x5ac0b7808d0a6a13ec03a80e282df03f41a4861302de023427d416f82d6033c42f80fd069201340b285db051a1e5c1048235099214dc22e833506320c5c29a80e30bee1cdc0ba878b033a06ac4e98d730d7105ae067885f01fa0d2402681650bb60a343cb82090c26023427d84c91d2e068c0ce816b06b614e407185f700ea1e2c4e9840d081e42c20b5c0fd0692184c42a808d09f60a343cb8209019e217c74b819d034613240268165046a117419a816b062a2a141f382150eb61d4c3b18779046105ae26485db1dce01443a7840d081e1c3432780650a0d05960b288d0825f006c54240fd81fa095407140fd81fa033c42f85cf0bee381c3c884fb0cc6042408ec52f10a904260848a84819f033c07ec24f0d11033e0678349051a1e5c309804d0a3a149c27d80e30a4614a442a84430bf61e2c3c887510ec6198c54284cb105630e43b683150462155465940cf849a149c3ce80e31c0e147427d408d814e15442e390a1023a020c26d85b1011a1d04297851d01fa207c276851d03ea033a07ec0830b6218ac046c11d01fa0234298851d1536020c26385330a5e029c2a885c7061a186c0268aa90e3604bc31187a30ea60e74281412f84a6265208ec5510b8e216a07ec53110f202362a8808d009a029c2e3861a811b14cc298808d08be025e12f8253002d023628e8533010613641aa85b10b7e14c429780a70aa2171c046809721420ccc07b80170bee1e2483880d919d2188c14a823504a6092c2558d0720b23fac7a581950796255a06cc25310f5025e28e808309da136c2978097002e22cc16682c5059633fc0b780cf91ee15fc1ec83d5149d025e2e3847e811b020c2d885550c561474297830e810714c4299852f0a3a029c2a885c70e0a0474191805b0c360134147828d19be020c04681e1074e01a41d68097002e087c5b5802b0132033c07e830f01b103f616685e9011e170c16580b50479036607b83330bee1e2483880d90756338c3bf820081b3418c7dd905920be0be46cb8feb06ca2d02067c61b051e005c0268220812f047404683ad00d20e9c2e38551014e186c0f08533010614740268cdf0a62138c04b80cf020e117a067c04d019e12f422140cf9536013402d81d3149229bc19a904f1f5e414c7fd83bd031e360414580330562069429e86ad20b22f0489086fb01b206e487482a3056d025e08e8531011a0eb426180e2811b020c08e851d0b8e1544053861b051a0a3c298852f049a138c0f2808d02d6099407e8107012e130c1d084710b66033a04bc11d0a3a14cc2e38551014e186c0268cdf049a05ac298828f04ca020c04680fd020e125404b828d0a5e138c0bc808903ca0a34147804d03a6005c06781d10afe2a6c46f85f1004a18c46818ed711aa23d422784ff0002375c0978de682f3079402d87d3011e07cc13680ce81fb09342e38551014e047430d828f04ca025c28e81e5051a016c19187050a5e138c2608179020603f43eb808f038200ac0f890ed043a078a0f8c17901720e8425e40cf83c607c406782d083c7005c31780f7132a0c347d0900b1bfe0dc47e4416b8a5e05aa0c3c25309550236297808d02d714c412981e5036614740ca408d8a62171c2a880a70c360a3c17e40838b8e1544053811d0c360a34147804d00b60c8c38285310a6614bc28e824d011a01ec045808303ca06cc0e88025024a17e40f1816b002e237c13481870886112c1d442698c360a34045808d051e0b3c0f281d1004a013402d87e1048609a413682fa8443094c22f41e384a6065643b887910e614ac43a4083811601ec08e851d0a66171c2a880a70c36013466f828f0a6214bc1d6819503c6094c04184bd10f221dc439886908ce1a143d7833a83c70a3414780170116090c3e44195823a0eb41d385c70aa2029c30d8533011614740268cdf051a14c429784410896090c1ee84c302ce0a3c0ca829503c61f220cac0f7051e378c2f4831a82d708840ca40a78aa216e430185af0b6e16ec306851d0a5e03dc253816b014e0e9c0f740df81be2f72253c5c709e2182c2e1449b90e2027c43c44278bba17544e342eb856e109c175446981be1cba0f5c5530c7216ac30b85a508e62df4317816103ea02fc034867903d509462e782510f19119e23384691a4a0d8c693446986ca0d9c7c144679ef634841b78f7c884f0dbc1b3902c87ef06d4688821087c700b439d43e1883a08642b8808e80931c2437186f3009109d613a804e87730f148b940d587fe190c2a580d50b310e6e323823a8463162c118854080f3164c1f5407780f201dc167435782ba1fea19dc86310fd0c9e42b84c285d735a41b18d6c857f0d5c6ef84be857b117c26042b9877219f2155c5d5094d0a766be8ddf19be0ec2061c0c31a3d0a0e28a8b830d6e0d04155427b851a2b8a135c059141d090e1cd80b884630f7c1c5869a83ff217411883b6830b175c385402185820082087c4671e39030e10c85e9084d025e2008069012d008e2ac833a8023004401183e2817f2ab421d808e80b7016c1f040a18ab22c9c12183270f41027e00b824d013e02fc06180a10aa60ae431d828904be20a4177818508d1028605f80d70142043a061c0bf01861db2087c79d017f027c14e810f013e0a7429284ad013e030c05f896e821f0bac2a440d58aaa043a05fc5250251027e06b80c3013e)) (q (ReplayFast.packedGroup 6 0x3c68f80e30fc101de0078d1f00f616c403b4083801e313c0618082809719f4093804b0107003c68f8585070e1b5a025c00f0b0a115c33e804b0ada14ea025c06d0116003c2c28b7d0b6616c42d2824d1a3e18e430280830095022e00786390c622df42d9847302c2347c62782c70fc101ee1e883d50dc901de07180458afe2df200fc1030195003e31c800f032e24d400f804500ee123c22f40778c72003c49a853704b501160de81270c7224d410c8c4f06e6214a00fc00f0c7224d429a825a801f01b431c807b001e17841ab80450685003e036807b049a003c0ae808b16fa16cc238801f00ee02940c1408b801e01ec126806d189e15cc4298264801f0934036807b0c721a2c31885b30ae615d4239817b001d01ee04580b900f605643fd835282b31fec29d8639097a1a2c2d9806d08e6056422b818282f705f413240b9817201ee03d817d057201b419040b982ba022c0368c4f0c7202e42cb8629097a060c1c984590a7502e60ae806d030619f404583530c720f5c25e408b80da18e4302808b08ea11c40ac85b30c5e0d0c139823a811701b431c808b16fa18c42d98473017205ec3f983fc82f7093431c82c70332232a041c083052502e60368639011618c40ae80b9096e10aa05cc08b0cfa18e425e85330dad022e29783d90afe18e404680e30b6216d42978481049a01b4465854f0526262405c808b074213c205cc56f09e1022e627849d06522dac182406d989e18e429282bb0382022c0f0817f0fea06042c887fb0d1616cc2398985002601b405c84bd0d8a1ccc24d40b981160784292817b0172313c3fa868b0b4a181425b83a31cc5078635a8d1f0b0a022c15d8c4f0ef61ca43fd83f904be1b5a0e3c56d0afd022e04585250485070629281eb08fd06fe1e080de837320d41d9882c83330234149419597be162a0bcc63f00e905d6127809e82df0a34456416d816a009c0fb843482d710f46b5850f09dd059615a82c1002d04e612280f0825f10143f5411d8baa176c55940c7818e0116297804481f703ec59240458a96047408583b5076201148808537065613e40148304823b18142a5801f0b9231e2085c3ff00e9031e3218074815b0a340f7861100d607140154043808602b406341098b9e05b428240fd85360b4a077c343059618ba071cb7d03ea1a2a067c5cf084d02ee1fc8074815f082414d85d50ac6133c5f482f10f421bb44e9873d081206fa03ac075015e215203ac07501761db42ac8a8480eb01d407784fb013e038c06782610d11033e07784fb150a132c05d876d00ea22ec40987a10f46033c376834901fa0a44146804d0f3a1e5c0b282070eb23434085810881fb02ec3b680751176204c06783490bb203bc27d8a85053e1c2c0d988f6819f1e8436e80ef09f601d445d876b019d03be03a88bb01761db42ec87990c0a171c2a780fd025e038c1118641069232e43cb82a5023a188c3d086ed01de2a1208ec0bb0eda2a142ac811c825f153c05d876d0f322a1409782130f1613c43b185bd09ae229c42f412f81761db403a88bb025e0a943cb85c70a9e03f43f88855150a0a2414a83230652071c0d9852b0a3a217a097c11d00ea22ec05d876d0bb204bc5938a84825f02ec37e876c81fb01d429882fc817701d43cc8605017603f427d85c70a9e186c31d863505f903f6126879d00ea027c07185c50f32181405d86350c36154c1a481a1150a317445d40bb817603f2084c7990812167c206840f08ee2a141c585410eca1da485b87090de6042207ec07509f6027c07185e1049a1e743cc85390a4e03f40b282630d6503f642f84c900ea22ec2ee820701fa1b8437887070b46103420781090ed60d22084c07511761e64231828f051a1a243cb82970d461f3c85e82e1034606745d9872481fb117405788550e8e085454240bb8c2609343ce80af10aa01d445d8799011a0d2428e85330a62217c22e80e30bba387c2fb87910cc6042434482890d7a08cc1aa816508b6110c19a82e705da405c8178f7d1b0204f425a40af81fa01d404f853501c501d63cc860500ea02ec58d80e3015e0d24097876d071a13ec70380ce825f1e64302807501762c6c07180af069209343ce87c101fb14bc27d40af81fa02bc3b640fd80ea02ec3e386370bd21cac0f68865101102be54280750176152c057820f025d02be07e84fb0f32181403a80bb1636038c2e68793062a084c3c58763099602bc42f8563114e238c2a140af8996152c302819903662ae42a1838b0aaa0ec423883fb07ea16ac20980ae825f1e6405d87c70c0a01d458d80e304261e2c3b18661114e217c29180ba81fb02ec54280fd0a32217a07ec7990c0a01d405d8b1b01c60e343b682130f161d8c3418645099e158c1698543052a2c3c3c040bb849e0954071885500ea1a2405d81f901fa0d2427d825311ee06cc097885f0a562a12097c55304aa038c42a80750f3214a443385fb0f161e443a88763150a160c61c8d2f15721db418a855507161a6c1f587ef017102ee12a80e310aa01d43cc8605049a094c3ce816b09f604bc703885f069217b4294855303de016c22e886708c201ac25d8d6318be02ec09c8e0482d7095411a853310ce11847e18f990f3e358a07ec25501c6215403a81f90692147447b8a8508d6217a03ac075019f09343ce407581fa0d24067885f0c26) (q (ReplayFast.packedGroup 6 0x25ac05ace07152102ce1298d071c2902c62f681cd0566057a03fca790ab229ea03cc07504a601e431c8219049e17ec220842a80f3084c06c406f8bee173c1098a9c80cb05241e1869280bb01d442685fa8053193c03240278b52171c0b8402583421d5a00cc6390119004e03783cb07760f1c03f8101002616cc1248433026a03a40784013877600641e583c700fe04e40e98029074a02c40808593070e1804009811b0a1204d40b480f7037a1182009c05d00f20094009802701661a445f24079870e164c0808beb06ea3454345807881632cfc61e81d718a900a608081f3039e072c012802917d62f94063865b001e1fec4f5407f8032040408b901300fe02cc05a80b101563d0474680c3049210cc079883d1ef1030e646801903a6170c480814080ff006408b9013191a04040e98beb2056053c0ad8d07018601fc0788f411ef208d41248fd3107a1be47468ff71202170c23a909482b7006408b901303a6056c0a0c1411fed056e219842d02022fac00c8117191a24040f9815b039209f42598f411ef220f40658e8c829f00a400c811703a605047fb81f3039505060ea8faa822f04041be8431029e009c32885c508bd01be1e38141203a058470680570126059c08b8e99206a01bc7c0815b02b901be1e3806f107a43847a386690cde1bd435589e902e6099c24382ac82cf074c0b083111c1905860ed8fb482b7056c3ff415d9ffe07547da414187960f1c0a0830b071d0566287853a829f0df42188b0a8283413c80b83a5027f38240ed8fae805704044dd802a82730c2c1be878281cb0394870413582023412099c539064104c62ec8666814f0a3c053839a81db10142a6806901d904b619084250911047631c85e70bc20fe415e408384ae212203ec24d12a100ae60b80c30b85007603a801d00fa0e5c2e884470662045451b8793062a09340948e070056097203ec01d072e007422381150a661eb200ec07d00ea11042f984ab0106007400b40838be6061a03ec12d0ba201d4007844100fa21ec5518923144217dc3c587910cc6020c54a8793062a14a40078aa309961d8c3438aa3154e0c3c118846c81071d8c297868d0a362a9c1c58c9d153901f6096807d01060d6c098813311ae2a3408e8521152104ce1ad852f0a362a6408e88d88263158c26785d1042633a43c884211135020e1ad8a8f11b614bc28d8a9f01062a5a03ec12d06b601d4220807d11b614a454b80830d0e2a7a03ec2130f1241c43c886630e8e1e2c3b1875100ea17441ad846308821e4c615807d00821a1c0988559092d04c62948a98825b0d6c03a800f0a66299c53885cd04261e2c3b18a6b0f2604b418a8a6d0e5a14841c5826f14d104b608e88d081db1ea41da40678dee1b2431380670fb210f435480ec824b27bc2ad4089805a1c0c3bb82e480a330ac12681a1109101360078074800f20ec00382610c7e1714567813104aa0b4200ac07b0d61001e41d85c50c7e2b3c12a8261009a04c40038869025a138c11386010a4e17f415f82eb05520f7c18a822507420eb40f2805101960cac27c801508e210240e8832501120e643a78125184e06e441b4051800e04cc21b847b081620d441c882d09920142099c8810c4a2212098c00f066104b63018007025901362e2863f159e154c02684831032095413080070659014610385d900a104be40c8074824f14d4523411d842615643c8847d05a633a433181bf0b15038e1528b88818702cc09c40bd8b9e047205cc6070cd902960a68dba811710fc230407d8baa04ca015c45700f9002e0458a41017a14c400587f714920ca4191821b0b8e14bc5238075022a127c06188050a3a00ac3f18b6b147606cc05c80a48187127c08a821b0c0e048c20d80d116de28ec05c8a4a814b029452f400b948214bc52080c309ae06bc07b8a4109ae002c69d8d7b1a9a1f7402086b90e220c7417982f51b0a2c5c6c6400b80163f447c7804100a619ac388831d05e60bd47ed8b171fc5002e06f8fa9006a002c02940df806622643ee40c396d22902005c6690cd6448438881ab00160c7205cc5d10bee1e2483887910cc6290c3dd86b101722cba05ec53100ea292c524851d0a5e084c3c88663093e291c08a848f035e28ec1698ce90b1602e624980de814b14ac52d408b9482267c29785310a3a291c4ce899b116a020e10987910cc6157416987df165e11f40df407b899215743d087a30f4a1d443a986631dce19341ae858a80ef17742ae829f16a101b603681a103f2077c03b8141045d01de36e8703027e08da036c1a10d9a0f9485b870706a208ba01fc1a1099608240da89c30ec213ac37086db007e0f943aa84f703ba150c2a38339026a0f240a7917e80973b9c3a887770e9e41c42ae86b103fa1eec27a8d5e801f18e40078359052a2434220806d189e012c00b80bd0186059c6ed8860809701dc31c800f102215e4627835908e605843f0841d1a3e012c429887880ef104c025800f121a0f6c20985ab04f201dc025800f102215e431c8359121a17946278605020e115c1fe83270fc2058423a83a50742292409888de80ef0934065800f020a2432025c527001f003c2b6804b001e347c03d82b88097012c0078d1f00f601dc04481c680ef012c0078d1f189e04bc0078d1f0b0a020c22b8077011616cc238853b07420e8c278408b989e) (ReplayFast.packedGroup 6 0x12a420f8036811301041bf850f0112002c02084f301322bf4608836d1be6314489083ad0cd22de459b40998082002c27985c70c2a02640ff841f069a002400084a9014a0db4054caf507e22b72000cb5707e20002052cc1907e22cf204cc00b074a213c01d809918320db457a40998b4a183c31684f30b9206340d686b9224243443888669125e2c1458e8b0d05ea0f24327839501320294223831f0012027c5708253183d02962e283008113010428784f318be31dc65b8c291be60fc44938b49074a328c1e48bfb1969020e5828b0915e20cf457a40818b8e185400840418b8e171405d853a807700ec582804115e101ce082810115c22d5c5af8e4f16a501662e383770721012e2e385c506fe056201ec14721cd00ee01a803317e900de0048b54805b2bd458484ff1639002e0868a4301de002c10b8a4a801700b400580ef049a095449d402d805a002c01b824d11d201644a3402d81e6290408484c9054a00dc2ea8a470aba020459580c502621e840d484a500960bdc05480412161002e0778535001600b41528207006e1754523855d010204c43d087a30dba1bb43b186e70d46084419c8241007a04dc04e818f029a045423180a501ea1a7c2678c9d0ca60bfc252402d8016081c01b802d01de01cc47c80b90076241c523829f09ea0c243d086dd045a04f444a407393aa016601680ef051a181c097400b81e200dc485800b005a03bc2e28075010625ec45a880b022e1814655898a801700dc01680ef0b8a02e401d8a470016241c0bc885a807703bc2e2863d157e031c224400b8c3a1574005803b00b20a840398e971666082c3a78751035641c43bb90f90f7601742c5407380e60a8487a87dc80e713242ae85d500e6142c28183c1032901ce1df83cb1cd50166264855d17d20c2431287a30f4a02c425787530d82193439a834e807713242ae85d5055614143a387530f4a1de43dd858b094606fa01bc61d00760424523855d00b201cc01680ef006e02e401d898b01070954077403780b200ec30e80ef001600dc104825512f501ce1f1800a80b309344ac403b807603cc520824d01de1d74130894e807703bc03b8126805b03bc0168a470c16186458d402d849a00ec016808301dd00ee0168969022200b449d82af005a253c2718073139e07e42a988e8805b044407781270aa6138c02c80e9121e0abc13581f9011200b41f187030eee08dc16f9069078600ea074c553055e186408989070342152c5058a470ab230dc61582050b3a08243a580e91391044e30580ef0c32044c58d8a468227154c089890a822f33ac02487a682270f8c0368559119d04462a78a40821b149c07741098a6a03ba079c53101dd03c609380ef849a2564524807501de2904377809f1c0e01e43c886630f16242c52285530046035452340ef949201d40778a450a5e084c3c88663148e127c2ac82d319d206fc5cd40ef9492006452540ed8ab203a63b287a31675006600c8074816f09740948e070f59023e44b8bef11b9006604780c30c72013400c824d0c0608ec49a8292811f003c3d68019018601e43c5824d001e04a4016825c80bf097409489c50f5a0f8c6e9404589a613440d38658803318e404680f100be18e400c8553002203b405b804d0432023c02280e901dd011631c80450726221a02fc08f0032154c00880ed00bd03c600c8553002203b404785f306a50046422801081db107431c81110aa6086400783e10fc201a4516825881d3023c00c8639016e1ed4162821b04f618b40598de2811f314c00c872b016e1fa410c800f01da023a00cc09f001e00643d640c3809a005a05bc5e1018602dc03a40c3809a17a400b40b7801e1f22026c0b7009a31c403a863b0c0608ec46186f705d2223205bc04d0a66097c03a8c71016e17cc22f8402816f013431d860304760bb403a80b704be047205bc63b0985013615d804d013e1eb203ec41d0bca10044004029826e02da00dc0c304a6218200ac0151432149c00d8a171212287c703807c803706dc00ac029143a00542ab8a1a802b006c00a8a1e80bb0f0414c401b80ba288406182350052287403c82d30f22198c00d82670fbe055c59783c113e9006e02e80c300f21e44331878b0dda1b7451082d3005228743ef8157046a272c00d890908aa2cbc1e0824d05320e7c4a890f9181a315c3f38209033e1f740cd81d5021209c4268809d021a044c08c401b818601e43c886630052287451087df03a6286c19b801a802b00542988a16802b005402e8a20802b030c0148a1d00f6287c00a8539140d02c62ea855d09921d143a38b330fba141203dc55d099208d403c81090fbe1cdc16987910fba1d1c33189270c9a2cbc1df8bfa802b00a450e80c3049a01ec00a89510f76055c0588a1f00f211543e087910cc6357459740c3802e287c058c26310c1017603a800f138900a603a852f142e14d450f802900ba1e2c3a88c2b143500a629a8a1f0a5e285c04f852f142e09344a8819d034602c429b8a070a46286429a8a1f0b9e1534264823500ba1e2c3c886dd0e8e1ff42aa88c704a2140c106832f005102c629780b10a6a287a058c24d082e285a00ec529016217cc06385ed003a094c70a845f0922184c16a8074803b147403c878b0f2a1c2414a82c504a620ec00e80c316ce03a4016895081d328ac3918a288187)))) (q (q (ReplayFast.packedGroup 6 0x30a4610867309620ef41f7402780a619cc39a87011859007e01885c901962d5a004c003000a00ac0048d790b9200c4019801f16a9002611485c912d6171c05a4003801200045888005004e11041148019154e00dc1e08003219e055c2424003804e000c002802d001500de004822900322a9c01384410006001400580dd005b0e0404140278002004e35480748013000c00086150762000458880090c2a0014005802b0a52162458e848115f22bc40ea861703ce20ea004c00300762bd4002800b0056000458885290b122c742408af903222c140048381020a041c0808b0915c22bb457283bf05e6026c01e400984a60014005802b00022c442948589163a120457c8af103aa185c30a81e70006171c30785c5162a058c171841f00122b8408184c5075e027c494400380022c44002800b070a0dec58a8b09077e000c0098037074e2c3458a85c90012352c5709167019a010c00f9173015611ba009caf10056185c30a81ef15ba076c41d4003800a002c1bd8003005a2bd458484ff00022c441df8385162a14a457883150056185c30a802707160e9c24081d903de2b7457c803900261b4c398917b05c60fa2009c18d12561abc00981ba804f000458883bf162a001458682f9008200240318ae122ce040c07c802722e5010658a803788422c62001c00500160dec5848af515e2063401581ad07e21b0456e871f0005001601580010b8e17141ad800516222bd401b8b0515e214ec0c684f3035a0fc435c86c1124e2b74868871f109e0e9c5848b0d077e0be41dc84b9068a123458c403780020014588835d1612171c2e2835b0a76143c58e83c309e60da458a8af515e202c47988ae502aa2c62002c00506b6171c2e280010a7613cc612804f180100161ad802b06d60d940028c19183a213c1c18b3117ce2e84618400586de0dac1ad80010b8e171429d8037000a2fd4602884f070602c45968c0b180e2ddc1e181551c7500de279804e805700042e385c518b62bf4608802b0cd2448401b835b0a76360c5f640378002316c57e800b005619bc39c85c5006e025c46f847d001601d4226845718bd00de2e28879003221dc43d84550a5221ca015c0551a4631442e3835b06ca3154181884f095209d2013cae5028e2bb2009cb13034900160c98c0080070e9c19f8b0c800301d41fc80050b8e183c2e2800b002614ec279800115fa2c545788027160a0d7c58483d30a1e2c7457a8df300ea0fc435c8add21a2024c1d28b0d00062be43eb84c0804f2bc457e83ad015100062e385c5002614ec279800b004e0f4c0008c0506da2fd40438059083e011c01b40018b8e1714009853b09e6009c28783d3000a00ac020808700b2213c20f8047001200045ad40418016001400985c70b8a14ec27980270a1e00ac1b6804f183100ae1e98c5f196e30a46f983f10d72249c5a490d101260e944278ca31906000c1e48c4522e6050c3e940278016026405280b88027171c2e2853b005601cc02084f30026009c058804b17da2f246328b81079e1dca025c04b177e302c5f3814b079e0a9a025c04b079e0f1c6188ca907e20e945a7404b80962f0c0518b728097052c798877316f500ae015800503ea1602015c0050b4a183c315802b0096094c123805e805701cc2d2860f0c560f540208013001600142e385ad0c2e171430a85ab0a76012c279808b005631545e48c1106c20f2c0a58c51131e30d420083ad059207bc86b402b8b5616942e2808b010213cc00985a90b4e02245df8bf917ce052c1e58145083e10a403e802b16ed022600c800b01120eb44978669224203a46f983611831022630b861503de02240ed8b3116522cfc0c6814b07961a3a044c5c5123d01ce0398040804f16942e2802680e7171c2e28c070a7613cc616804f945e37ca020c01315da2c640a585c70b8a14ec2798af115fa2bd41f88f3115ba0f1c1d28b0c8027171400940058b8a02241c38005002712dc07280ff08c100160028af116022bf402084f315da052457a83f11e622b741d28b0d078e2c62002c089070e02ec044804109e6004c072804f093e185c30782ef0b4a16b412589bb00e6001449786690cde44843558df3185a2f0c60a8157069500166268bc9182200145c0404f8b8a118422d841f00e6013c0628406809f00cc049804f0cd219ac89591210cee03bc62687cb170103be6f98595166103a66f98c1c81cb171404a84b7080e116c062c3d30255017e2e2812b08bd004e04485c5018a117c2188461096e127c00580bb0882169402f836118aa31b45e98c9702920b740fd80270026437202fc0890b8a031422f8431083e118425b804109e61694013805f18fa31a45e78c8518320524143405f8aaa185c30782ef0b8e18542e483a1075a27340f7805e818b040404440bb811217245f88387001602ec5fc836117ea0e841d68bfd165a0f140628b7701f62d5407280ff1c7605245df40e58b8a118425b80e5177d03160a98e3a81770e1c5f380b11c9e2dda058c5c502021c72044c0410a52022402084f3001602640588b150173317c64a836119060eb45a483f1185102c600580a515fa2c04584835f160a0e841d68b0d15ba0f1401c81db02ee055c58c40a580160db41b38c7d18aa0eb47258b3e81332bc45fc8367180902262e383d306fe002c0448af1180a0db45fa80870606) (ReplayFast.packedGroup 6 0x2a5448b824d004202dc0638a9103f21f0c5474013849e004a011c24d001a259412680230a5e25ac04686130a3a15444b481e7036614ac4b34023849a25a401380790f1241c43c886630e8e1e2c3b1823500461734475852f12d615646608b2717de055c141824d0a3a093c4aa402380320132010c00d152a006c4b288d709aa277200ec03100e9003600e800d0042027c10d828d050a154c01181c5038607bc0358069146e198421d80bf02ca00ba011c5531115008604f800d003a0a3403c878b0ec61d442a98c39062a00640f38075007e154c01a821b050a181c0d981c503862ae4630838b061e1a6c1db83f3080201ac16080210d4a01040568415016500360068051013e01e43c58763003a00ac26e875118720c5401e800b034603ac3c886630dba154c0e9801900ea23044f3820d0046018439f89e2801b027c03c878b003a00ac26e8751007a002c0ce81a301d6013c30284630dda1b7400c80750096006c0068211041a027439e88e0801b01d424f800d0dfe135406c4051813e094c43a404f813e01e43c5801d00061e44331855308f6236c00c888308ca008c46c852311b900f601e8253013d00f600e85530a6e006404f80790f22198c3c5887710f6008c43a402b8032093404f80790f1625a400e87910cc6154c015896b004625ba015c24d12d2027c03c878b01aa01d200ec17500ea00741268293013e01e43c5878920e200ac02781a100320144302803d00a623ec49084d50035014e44988a11122227444f855901f9014637680030f1e11ec10488931142043c686402b849a027c03c878b0ea200ac61c89688057013c00e824d0526027c03c878b0ec613944b481290c0a003c01e802a809f093404f80790f161b743a88c2b09d216841158968809b09344b7401d803a027c03c878b0ea220ec0288874803b138c1268075009e007406380b6803b027c10d84e3009a014c703896b016e01ec00e896680a7027c026821b09c6247403d80b7003a2462027c09f09c6039c05b404d803209da025c5530061011e03c8026800318040238263009a012c0008539001614d402780551085012e131804b000314e436485e10c0618fc34e800102da0c1a025c053009e0fe400582630a620154026824d0096212202ac05500ae0f32029c053009f14e40274055824a015402c8d3103b6332a02cc05903b6334c1af8ccc80b334cc1af8d3880ab01541b68361027d015666a83671f46076c700405384720e24005404f8a4e08fa026c6010099011e12a8263008d013602d83cc808f18fc161826102660934293807106ae060c04a80670a620c540078003109211ec023404b800e20fa023c831081620b44188833106a081c2ef80e0800300040b54043800210e2020c001010900fe00080c8807b000416c403b80020de201cc0010d7d00de0008930806b000442d4031800232aa017c1210d4900b601f83f6804f005c06b8001004e004c28e802f018601bc3c490710f22198c3c58763061e005c2a7858b00ea0f7c0538379005a2a74490834113cd00b601688b901c61282017c347002d00b6000860500ea191c009854f049a17cc12f812d098500ae4b5896f11d625240da8df0804f14bc009c09f0122097c04f88708007000c00987c8803f0a7c36e84e08027098c1984005800210bc16c40038662094c00189c5000a14bc00c88831172374c14f86330a3a29da004c001159d000e127800304c21f22001c001000a013444185cd0006161c03a88b90a9e14041bc87a3094201fc071400384c21f240018005813e29d2001c52f14f50006000810b0026007c0048ae5000a2c542188b09162200040138b0506ba000a013c00500262c540048ae502022c4458c83c10002161c2e385c5070a118427c849f17d60fb458080db0e5d004e00f8009000a000430786150b32161c2e385a50b8a16ac013802b005a000c1ad836506d6004c27c8383086a325c2308beb0782127c636846907d900b665684311922000c65783cb0b8e183c2e2835b06c2118464084c309f22fac35d8c2518e608d45fd89270fba3002015c0010c1e18542cc8009003e009c002802b020232b2015c0010006000430786150b32002400f8027000a16942d5836b00260e0c08084348027320c2188012804f16942d58b9103d204ac005838306d62e1a00fc0010a6e002400280010c1e18542cc85c50312007c5728b1508be122c22d401f8016183c2e2813b08be116c26180ff17220d945c54009800a000430786150b32171429b800b00120624013813b08be183c2e2801e804f00240008537000a183c2e28b1508be007e22d81070985004e63e8c8106ca2c12004c615000214dc29180d302562c5c307859907060ec2002c4410025000e29b800a800301d40018005020e0004354400580020014005800300ea183c0c54003800200246128003000a171c2e28c0101be08d424d4009800a002c294802b001216240018005003e171c2e2887110f20944439401f8b8e171400f887110f21cdc439401f81be08d42e385c50935002600180050056002416d820308461b52004c02b000200140018009003e009c4dd823501be30045df801b0b9225ac11a80df0b8e06c416e82290032391426e8ac8804f00040028009001625fc03a401f984a2f0c0138031006a00bc00f8b5718322cc408283a700aa)) (q (ReplayFast.packedGroup 5 0x3400d853110e201b40034003802a004c006807508f6000c0008a710c7e006c533800514da09344af806d1222002429389d7022e29a2002c00d00ea11ec008800508b221aa001c00d002611442f1863f0006197a00bc25500190056298800c80270984006400b866a002a001c413000500463028002801f126400c400d802601d401886050056012c00e801b0aa60044006802d002a003c2ac802f003200d400b80230042176414f80a080470a3410d80330046034414090a5004e0a540d981848067106401b4023824600fa00bc00f00ea00c4302802b0096007400d8553001a00b400a803b0baa028414f8295005e006414684cd0f4a1b8426585590046005c010820d043605bc13f80ed0ec606cc3a987770822207432681a3033a047c17990b0805f003c01680150ab201d401886050056012c011800d00360a6c00b80490ed21e9c66e86230716175c4e68026805b01d401886050056012c011800f018e006c0098523003202bc01d402b849a01d4018802b005a00542a580430526097c017402d802600ac01e801d001a008c00784cb0ab200b400c402b80460074006802b007a00c40638015049e006c03680168057008c00e800d007a0684009801d001a008c62e802080470934011401d8a5e005428e802a801f01d4018800f003900ae03a8031001e153c2718587007600bc299802b002603dc267803900820a7405e85030eb61d4c3b18779170616347d88d85006624bc0ea818f08f10106267800f139a039c1c580cf0a3e327201cc03b099e002c018807500722734229838b0f7a0d8c1b28d96807f154c056400d801a2a4a01ec00d123d00ee0068a9a807300341ce4031801a1f22017c00d10f100ae006830c804f00345374023801a25b2010c00d135d00760068aa8803300344f24017801a237a00ac00d1549004e550800d80260034023878920e21e2c3b1808d0c12009c28e8551012e008c00c801d066221ec4398875003602bc0b78858801b025c0068870802701d4009852f0032005c4908aa7002a279c01380790f161d8c28e8a9d06822a8a00ac019002e2484009852f154e099c2a7803b002a009c11a80790f221e54331870917de41a411b806516cd005e0138017049e006a00bc019002614bc109878b0f221d8c33180170b7a135c187802b00422a6454f88a70005005e009851d04261e44331874700320b6c00b85cd00260c3c07e8021000600ac4f18a99153e086c26780390a0614cc222402b85a60a8467482130f22198c3a3878b0ec60b6c00b823517de162c48c891b00ba133c28a90fd0a85008623d808e80270034009809100f200340098a170032) (q (ReplayFast.packedGroup 3 0x1d4001800d0002098c43d400380260034001801b0c7e005c12685310a6a14e42938007000a26b44d489a7022e01b44be800911e10016009800d0006005c12680050a6214d429c84590a4e001c31f801b02a2004c006800b0a6a14c4548801b0006005c12685390a4e001c54c84c9004a247431f813d026e002418989e28017004c0068003002e093400285310a6a14e422c8527000e006c31f800b151a01b448c801f001242f4007813d0051002e00584f50aba01dc3d087a305ae1b743a990bd041a193406084c90089001e009801b127a25ac4b38965001613d426484fc800b003429c800d0a6a093442488770026) (ReplayFast.packedGroup 0 0x2098c0064001905e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34176 : (runProg 6 (evenMask 217) (s34176,get4 s34176 0) p34176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h12 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4562 u42 42) u106 106),(R Z7675 u111 111),(R u1 Z5 1)⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5583 u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u102 Z2071 102),(R Z6382 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7009,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4878 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1496,(R (R Z5768 u42 42) u106 106),Z1496,Z1496⟩,⟨Z2402,Z6610,Z2402,Z2402⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨(R u92 Z582 92),(R Z5231 u117 117),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1680,(R Z5994 u68 68),Z1680,Z1680⟩,⟨Z2633,(R Z6759 u68 68),Z2633,Z2633⟩,⟨Z3614,Z7272,Z3614,Z3614⟩⟩,⟨⟨Z804,Z5423,Z804,Z804⟩,⟨(R u116 Z1852 116),(R Z6190 u88 88),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2875 u117 117),(R Z6865 u68 68),(R Z2875 u117 117),(R Z2875 u117 117)⟩,⟨Z3835,Z7475,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4702,(R (R Z7727 u88 88) u111 111),(R u65 Z28 65)⟩,⟨(R u121 Z1279 121),(R (R Z5616 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z6426 u83 83),Z2194,Z2194⟩,⟨(R (R Z3232 u61 61) u64 64),Z7048,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4936 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R (R (R Z5784 u42 42) u106 106) u117 117),Z1563,Z1563⟩,⟨(R u46 Z2455 46),Z6656,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3446,(R Z7164 u111 111),Z3446,Z3446⟩⟩,⟨⟨Z641,(R (R Z5276 u42 42) u106 106),Z641,Z641⟩,⟨(R u102 Z1739 102),Z6030,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 Z2698 116),(R Z6786 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3656,Z7300,Z3656,Z3656⟩⟩,⟨⟨Z882,(R (R Z5464 u42 42) u106 106),Z882,Z882⟩,⟨(R u102 Z1951 102),(R Z6244 u83 83),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2946 57),(R Z6888 u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3882,(R Z7538 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4780 u12 12) u117 117),Z7798,(R u1 Z45 1)⟩,⟨(R Z1364 u28 28),(R (R Z5666 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6472,Z2242,Z2242⟩,⟨(R u126 Z3303 126),Z7074,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z457,(R (R (R Z4969 u42 42) u78 78) u106 106),Z457,Z457⟩,⟨Z1590,(R Z5834 u117 117),Z1590,Z1590⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6715 u68 68),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3506,Z7197,Z3506,Z3506⟩⟩,⟨⟨(R u46 Z670 46),Z5320,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1789 u3 3),Z6076,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6810 u68 68) u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3750,Z7377,Z3750,Z3750⟩⟩,⟨⟨Z1050,Z5493,Z1050,Z1050⟩,⟨(R u7 Z1986 7),(R Z6296 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6911,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4046 u12 12),(R (R Z7582 u83 83) u88 88),(R Z4046 u12 12),(R Z4046 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4828 u12 12) u42 42) u106 106),(R Z7843 u111 111),(R (R Z268 u5 5) u8 8)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5706,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2294 u106 106),(R Z6520 u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3333,(R Z7101 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z523,(R (R (R Z5020 u42 42) u78 78) u106 106),Z523,Z523⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5958 u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R (R Z6737 u68 68) u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3568,Z7233,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5374 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2833,(R (R Z6834 u68 68) u88 88),Z2833,Z2833⟩,⟨Z3801,(R Z7418 u83 83),Z3801,Z3801⟩⟩,⟨⟨Z1110,(R (R (R Z5547 u42 42) u106 106) u117 117),Z1110,Z1110⟩,⟨Z2035,(R Z6338 u111 111),Z2035,Z2035⟩,⟨(R u121 Z3045 121),Z6940,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R Z4330 u42 42) u106 106),(R (R Z7620 u83 83) u111 111),(R (R Z4330 u42 42) u106 106),(R (R Z4330 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4574 u42 42) u106 106) u117 117),(R Z7699 u88 88),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),Z5592,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R (R Z6392 u82 82) u111 111),Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z7018,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4894 u12 12) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1530 126),(R (R Z5772 u42 42) u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2412,Z6626,Z2412,Z2412⟩,⟨Z3413,(R Z7149 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R Z594 u68 68),(R (R Z5237 u42 42) u106 106),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u65 Z1695 65),(R Z6002 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),(R Z6764 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3619,Z7278,Z3619,Z3619⟩⟩,⟨⟨Z809,Z5430,Z809,Z809⟩,⟨(R Z1866 u68 68),Z6204,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2888,(R Z6870 u68 68),Z2888,Z2888⟩,⟨Z3858,(R (R Z7494 u82 82) u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4722,Z7772,(R u65 Z33 65)⟩,⟨Z1296,(R Z5639 u117 117),Z1296,Z1296⟩,⟨Z2207,(R Z6434 u83 83),Z2207,Z2207⟩,⟨Z3255,(R Z7057 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1572,(R (R Z5788 u42 42) u106 106),Z1572,Z1572⟩,⟨Z2461,Z6670,Z2461,Z2461⟩,⟨Z3471,Z7179,Z3471,Z3471⟩⟩,⟨⟨(R Z649 u78 78),Z5292,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u102 Z1757 102),Z6042,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z6790 u68 68) u111 111),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3666,(R Z7314 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z932,(R (R Z5468 u42 42) u106 106),Z932,Z932⟩,⟨(R u102 Z1960 102),Z6260,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z3974 u12 12) u78 78),(R Z7545 u82 82),(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R Z4789 u12 12) u42 42) u106 106),(R Z7812 u111 111),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1377 92),(R (R Z5670 u42 42) u106 106),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2259,(R Z6484 u111 111),Z2259,Z2259⟩,⟨Z3315,Z7078,Z3315,Z3315⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4989 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1595,Z5861,Z1595,Z1595⟩,⟨(R u57 Z2509 57),(R (R Z6720 u68 68) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7208 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5330 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1796,Z6086,Z1796,Z1796⟩,⟨(R u126 Z2809 126),(R (R Z6814 u68 68) u83 83),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3762,(R Z7392 u111 111),Z3762,Z3762⟩⟩,⟨⟨Z1070,Z5509,Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R Z6306 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6916,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4086 u78 78),(R Z7604 u83 83),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R Z4839 u12 12) u42 42) u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1461,(R (R Z5756 u42 42) u106 106),Z1461,Z1461⟩,⟨(R u46 Z2300 46),Z6570,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3351,Z7110,Z3351,Z3351⟩⟩,⟨⟨Z535,Z5196,Z535,Z535⟩,⟨Z1635,(R Z5966 u68 68),Z1635,Z1635⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6743 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3579,(R Z7243 u88 88),Z3579,Z3579⟩⟩,⟨⟨Z761,(R (R (R Z5378 u42 42) u106 106) u117 117),Z761,Z761⟩,⟨Z1829,Z6148,Z1829,Z1829⟩,⟨Z2842,(R Z6849 u68 68),Z2842,Z2842⟩,⟨Z3809,(R Z7437 u88 88),Z3809,Z3809⟩⟩,⟨⟨(R (R Z1125 u82 82) u88 88),Z5551,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2052 u8 8) u38 38),(R (R Z6352 u82 82) u83 83),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u121 Z3057 121),(R Z6952 u82 82),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4408 u117 117),(R (R Z7627 u83 83) u111 111),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4590,(R Z7708 u88 88),(R u65 Z20 65)⟩,⟨(R u57 Z1253 57),(R (R Z5608 u42 42) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2105 u42 42),(R (R Z6406 u83 83) u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3201 126),Z7038,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4923 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1544 126),(R (R Z5776 u42 42) u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2417,Z6634,Z2417,Z2417⟩,⟨Z3424,Z7154,Z3424,Z3424⟩⟩,⟨⟨Z609,(R (R Z5268 u42 42) u106 106),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z6010 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2647 116),(R Z6774 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3633,Z7283,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),Z5436,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z6214,Z1888,Z1888⟩,⟨(R u116 Z2905 116),(R (R Z6875 u68 68) u111 111),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z3862,(R Z7505 u82 82),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4742 u12 12) u78 78),(R Z7779 u111 111),(R u1 Z37 1)⟩,⟨(R u92 Z1326 92),(R Z5647 u117 117),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2224,(R Z6446 u83 83),Z2224,Z2224⟩,⟨(R Z3261 u111 111),Z7062,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4952 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u23 23),Z5814,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2472,(R Z6680 u111 111),Z2472,Z2472⟩,⟨Z3491,Z7184,Z3491,Z3491⟩⟩,⟨⟨Z654,Z5304,Z654,Z654⟩,⟨Z1770,(R Z6050 u83 83),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6798 u68 68) u82 82),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3690,Z7337,Z3690,Z3690⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5472 u42 42) u106 106),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6268,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2955 121),Z6897,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3998 u12 12),(R Z7551 u82 82),(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z4803 u12 12) u42 42) u106 106),(R Z7820 u111 111),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u92 Z1426 92),Z5686,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2274,(R Z6502 u88 88),Z2274,Z2274⟩,⟨Z3320,(R Z7088 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z5012 u42 42) u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1601,Z5866,Z1601,Z1601⟩,⟨(R u57 Z2521 57),(R Z6726 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,(R (R Z7212 u82 82) u111 111),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5342 u42 42) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1813,Z6100,Z1813,Z1813⟩,⟨(R u126 Z2816 126),(R Z6821 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3776,(R (R Z7400 u82 82) u88 88),Z3776,Z3776⟩⟩,⟨⟨(R Z1075 u117 117),Z5519,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),Z6320,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4216 u42 42) u106 106),(R Z7611 u83 83),(R (R Z4216 u42 42) u106 106),(R (R Z4216 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R Z4862 u12 12) u42 42) u106 106),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8) u23 23)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5760 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6580,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3357,(R Z7120 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z543,(R (R Z5212 u42 42) u106 106),Z543,Z543⟩,⟨Z1659,(R (R Z5974 u68 68) u82 82),Z1659,Z1659⟩,⟨(R Z2611 u82 82),(R Z6748 u68 68),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3594,Z7261,Z3594,Z3594⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5395,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R Z1839 u52 52),Z6172,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2856,(R Z6856 u68 68),Z2856,Z2856⟩,⟨Z3823,Z7455,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z1169 71),(R Z5562 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2057 102),(R Z6366 u82 82),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3069,Z6975,Z3069,Z3069⟩,⟨(R Z4456 u117 117),Z7654,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4614,(R (R Z7715 u88 88) u111 111),(R u65 Z24 65)⟩,⟨(R u121 Z1271 121),(R (R Z5612 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6418 u83 83),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),(R Z7042 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R Z4928 u78 78),Z387,Z387⟩,⟨Z1556,(R (R Z5780 u42 42) u106 106),Z1556,Z1556⟩,⟨Z2425,(R Z6644 u111 111),Z2425,Z2425⟩,⟨Z3430,Z7159,Z3430,Z3430⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5272 u42 42) u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1728,(R (R Z6018 u68 68) u111 111),Z1728,Z1728⟩,⟨(R u116 Z2693 116),(R Z6781 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3645,(R Z7293 u82 82),Z3645,Z3645⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5446,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R Z1897 u5 5),Z6234,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R Z2928 u88 88),Z6884,(R Z2928 u88 88),(R Z2928 u88 88)⟩,⟨Z3868,(R (R Z7518 u82 82) u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4750 u12 12) u78 78),Z7787,(R u1 Z41 1)⟩,⟨Z1358,Z5652,Z1358,Z1358⟩,⟨(R Z2238 u111 111),Z6460,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3293 126),(R Z7069 u83 83),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4957 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1583,Z5829,Z1583,Z1583⟩,⟨Z2499,Z6700,Z2499,Z2499⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z661 46),Z5311,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1779,(R Z6060 u88 88),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z6802 u68 68) u82 82),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3706,Z7364,Z3706,Z3706⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5481,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z6282 u111 111),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2959 121),(R Z6903 u82 82),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4014 u12 12),(R (R Z7561 u82 82) u111 111),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4816 u12 12) u42 42) u106 106),Z7829,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5699,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2287,(R Z6512 u88 88),Z2287,Z2287⟩,⟨Z3325,(R Z7095 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z5016 u42 42) u78 78) u106 106),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1605,(R Z5871 u117 117),Z1605,Z1605⟩,⟨(R u121 Z2541 121),(R Z6732 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,(R Z7222 u83 83),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5353 u42 42) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,(R Z6120 u83 83),Z1817,Z1817⟩,⟨Z2827,(R (R Z6830 u68 68) u88 88),Z2827,Z2827⟩,⟨Z3784,(R Z7406 u82 82),Z3784,Z3784⟩⟩,⟨⟨Z1082,(R (R Z5543 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u71 Z2019 71),Z6328,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z6933 u83 83),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4246,(R (R Z7615 u83 83) u111 111),Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z4866 u12 12) u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1485,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6592 u111 111),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3375,(R Z7124 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u92 Z575 92),Z5223,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u1 Z1672 1),(R Z5982 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,(R (R Z6753 u68 68) u88 88),Z2629,Z2629⟩,⟨Z3609,Z7267,Z3609,Z3609⟩⟩,⟨⟨Z791,Z5416,Z791,Z791⟩,⟨Z1846,(R Z6180 u82 82),Z1846,Z1846⟩,⟨Z2869,(R (R Z6860 u68 68) u111 111),Z2869,Z2869⟩,⟨Z3828,Z7468,Z3828,Z3828⟩⟩,⟨⟨Z1197,(R Z5577 u117 117),Z1197,Z1197⟩,⟨(R u102 Z2067 102),(R Z6374 u82 82),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7002,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4478,Z7668,Z4478,Z4478⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4564 u42 42) u106 106),Z7677,(R u1 Z6 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5585,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u102 Z2072 102),(R Z6384 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7012,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4879 u12 12) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1497,(R (R Z5769 u42 42) u106 106),Z1497,Z1497⟩,⟨Z2404,Z6614,Z2404,Z2404⟩,⟨Z3386,Z7145,Z3386,Z3386⟩⟩,⟨⟨(R u92 Z584 92),Z5232,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u65 Z1689 65),(R Z5996 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),(R Z6760 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3615,Z7273,Z3615,Z3615⟩⟩,⟨⟨(R Z805 u78 78),Z5424,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u116 Z1856 116),(R Z6192 u88 88),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2876,(R (R Z6866 u68 68) u111 111),Z2876,Z2876⟩,⟨Z3837,Z7479,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4714 u117 117),(R Z7729 u88 88),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),(R Z5628 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z6428 u83 83),Z2196,Z2196⟩,⟨(R (R Z3233 u61 61) u64 64),Z7049,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4937 u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1565,(R (R (R Z5785 u42 42) u106 106) u117 117),Z1565,Z1565⟩,⟨(R u46 Z2456 46),Z6658,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3447,(R Z7167 u111 111),Z3447,Z3447⟩⟩,⟨⟨Z644,Z5287,Z644,Z644⟩,⟨(R u102 Z1744 102),Z6032,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6787 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3661,Z7301,Z3661,Z3661⟩⟩,⟨⟨Z884,(R (R Z5465 u42 42) u106 106),Z884,Z884⟩,⟨(R u102 Z1953 102),Z6248,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3883,(R Z7539 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4781 u12 12),Z7799,(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R (R Z5667 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2247,Z6476,Z2247,Z2247⟩,⟨(R u126 Z3304 126),Z7075,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4977 u78 78),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1591,Z5836,Z1591,Z1591⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6716 u68 68),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3517,Z7198,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z5323 u117 117),Z705,Z705⟩,⟨(R Z1790 u3 3),Z6078,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6811 u68 68) u83 83),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3754,Z7378,Z3754,Z3754⟩⟩,⟨⟨Z1051,(R Z5504 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1987 7),(R Z6298 u83 83),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6912,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4058 u78 78),(R (R Z7584 u83 83) u88 88),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4829 u12 12),Z7845,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5753 u42 42) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2295,(R (R Z6524 u88 88) u111 111),Z2295,Z2295⟩,⟨Z3335,(R Z7102 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z525,(R Z5034 u78 78),Z525,Z525⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5960 u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,(R Z6740 u68 68),Z2560,Z2560⟩,⟨Z3570,Z7234,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5375 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,Z6138,Z1823,Z1823⟩,⟨Z2836,(R (R Z6835 u68 68) u88 88),Z2836,Z2836⟩,⟨Z3803,(R Z7419 u83 83),Z3803,Z3803⟩⟩,⟨⟨Z1112,(R (R Z5548 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2036,(R Z6340 u111 111),Z2036,Z2036⟩,⟨(R u121 Z3047 121),Z6942,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4362,(R Z7622 u83 83),Z4362,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4578 u42 42) u106 106),(R Z7704 u88 88),(R u1 Z17 1)⟩,⟨(R u57 Z1244 57),(R Z5594 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),(R Z6398 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3197 126),(R Z7019 u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4900 u12 12) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1533 126),(R (R Z5773 u42 42) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z6628,Z2413,Z2413⟩,⟨Z3415,Z7151,Z3415,Z3415⟩⟩,⟨⟨Z599,(R (R Z5248 u42 42) u106 106),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z6004 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2642 116),(R Z6771 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3620,Z7279,Z3620,Z3620⟩⟩,⟨⟨Z811,Z5431,Z811,Z811⟩,⟨Z1871,Z6206,Z1871,Z1871⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6871 u68 68) u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3859,(R (R Z7495 u82 82) u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4734 u12 12) u78 78),Z7776,(R u65 Z34 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5642,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2217,(R Z6436 u83 83),Z2217,Z2217⟩,⟨(R Z3258 u111 111),Z7059,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4949 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1574 u23 23),(R Z5807 u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2463,Z6672,Z2463,Z2463⟩,⟨Z3472,Z7181,Z3472,Z3472⟩⟩,⟨⟨(R Z650 u78 78),Z5293,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1762 u106 106),Z6044,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2703 116),(R (R Z6794 u68 68) u82 82),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3668,(R Z7325 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z5469 u42 42) u106 106) u117 117),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1962 102),Z6262,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z3982 u12 12),(R Z7546 u82 82),(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4795 u12 12) u117 117),Z7814,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1393 u83 83),(R (R Z5671 u42 42) u106 106),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6492,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3317,(R Z7079 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4990 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨Z1597,(R Z5863 u117 117),Z1597,Z1597⟩,⟨(R u57 Z2512 57),(R Z6723 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7209 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z714 7),Z5333,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1799,(R Z6090 u111 111),Z1799,Z1799⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z6815 u68 68) u83 83) u111 111),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3763,Z7394,Z3763,Z3763⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5511 u42 42) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z6308 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,(R Z6919 u83 83),Z3018,Z3018⟩,⟨(R Z4094 u78 78),(R Z7605 u83 83),(R Z4094 u78 78),(R Z4094 u78 78)⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R (R Z4859 u12 12) u42 42) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5757 u42 42) u106 106) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z6572,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩,⟨⟨Z538,(R (R Z5198 u42 42) u106 106),Z538,Z538⟩,⟨(R u92 Z1638 92),(R Z5968 u68 68),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6744 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,(R Z7244 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z762,(R (R Z5379 u42 42) u106 106),Z762,Z762⟩,⟨Z1831,Z6152,Z1831,Z1831⟩,⟨(R Z2848 u23 23),(R Z6850 u68 68),(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3818,(R Z7438 u88 88),Z3818,Z3818⟩⟩,⟨⟨(R Z1126 u88 88),Z5558,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z6356 u82 82),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u121 Z3058 121),(R Z6953 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R (R Z4430 u42 42) u106 106),(R Z7629 u83 83),(R (R Z4430 u42 42) u106 106),(R (R Z4430 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4594,(R Z7712 u88 88),(R u65 Z21 65)⟩,⟨(R u57 Z1254 57),(R (R Z5609 u42 42) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2121 121),(R (R Z6408 u83 83) u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z7039 u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4924 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1547 u78 78),(R (R Z5777 u42 42) u106 106),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2418,Z6636,Z2418,Z2418⟩,⟨Z3425,(R Z7155 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z615,(R (R Z5269 u42 42) u106 106),Z615,Z615⟩,⟨Z1706,(R Z6012 u68 68),Z1706,Z1706⟩,⟨Z2651,(R Z6775 u68 68),Z2651,Z2651⟩,⟨Z3635,(R Z7284 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z827 1),(R Z5439 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1893 u5 5) u38 38),Z6216,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u116 Z2910 116),(R Z6877 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z3863,(R Z7506 u82 82),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4745 u12 12) u78 78),Z7782,(R u1 Z38 1)⟩,⟨(R Z1339 u82 82),(R Z5648 u117 117),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2225,(R Z6448 u83 83),Z2225,Z2225⟩,⟨(R Z3263 u111 111),Z7063,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4953 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1580,Z5816,Z1580,Z1580⟩,⟨(R Z2479 u64 64),Z6688,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3493,(R Z7185 u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u46 Z656 46),Z5306,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1771,(R Z6052 u83 83),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6799 u68 68) u82 82),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3691,(R Z7346 u88 88),Z3691,Z3691⟩⟩,⟨⟨Z1023,Z5474,Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u110 110),Z6272,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6898 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4002 u12 12),(R Z7552 u82 82),(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4809 u12 12) u117 117),Z7823,(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5694 u117 117),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2275,(R Z6504 u88 88),Z2275,Z2275⟩,⟨Z3321,(R Z7089 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z493,(R (R (R Z5013 u42 42) u78 78) u106 106),Z493,Z493⟩,⟨Z1602,Z5868,Z1602,Z1602⟩,⟨(R u57 Z2522 57),(R Z6727 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,(R Z7219 u83 83),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z5345,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z6102,Z1814,Z1814⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6822 u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3778,(R Z7402 u82 82),Z3778,Z3778⟩⟩,⟨⟨Z1076,Z5520,Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z6322,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z6926,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4218,(R Z7612 u83 83),Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z4863 u12 12) u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1476,(R (R Z5761 u42 42) u106 106),Z1476,Z1476⟩,⟨(R (R Z2344 u110 110) u111 111),Z6582,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3359,(R Z7121 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z544,(R Z5218 u117 117),Z544,Z544⟩,⟨(R u1 Z1663 1),(R (R Z5976 u68 68) u82 82),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R Z6749 u68 68),Z2613,Z2613⟩,⟨Z3596,(R Z7262 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5401,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R Z1843 u52 52),Z6174,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2859,(R Z6857 u68 68),Z2859,Z2859⟩,⟨Z3824,Z7461,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z1171 71),Z5563,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2058 102),(R Z6368 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3071,Z6976,Z3071,Z3071⟩,⟨Z4462,Z7656,Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4618,(R Z7718 u88 88),(R u65 Z25 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6420 u83 83),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7045,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4932 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1557,(R (R Z5781 u42 42) u106 106),Z1557,Z1557⟩,⟨Z2426,Z6650,Z2426,Z2426⟩,⟨Z3441,(R Z7160 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R Z623 u5 5),(R (R (R Z5273 u42 42) u106 106) u117 117),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z6020 u68 68) u111 111),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 Z2695 116),(R (R Z6782 u68 68) u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3647,(R Z7294 u83 83),Z3647,Z3647⟩⟩,⟨⟨Z869,Z5449,Z869,Z869⟩,⟨(R u102 Z1899 102),Z6236,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,(R Z7532 u82 82),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4774 u12 12) u42 42) u106 106),(R Z7788 u111 111),(R u1 Z42 1)⟩,⟨Z1359,(R (R Z5663 u42 42) u106 106),Z1359,Z1359⟩,⟨Z2239,Z6464,Z2239,Z2239⟩,⟨(R u126 Z3294 126),Z7070,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z436,(R Z4964 u78 78),Z436,Z436⟩,⟨Z1586,Z5831,Z1586,Z1586⟩,⟨Z2500,(R Z6708 u111 111),Z2500,Z2500⟩,⟨Z3501,Z7194,Z3501,Z3501⟩⟩,⟨⟨Z663,Z5315,Z663,Z663⟩,⟨Z1782,Z6068,Z1782,Z1782⟩,⟨(R u116 Z2713 116),(R (R Z6805 u68 68) u82 82),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3729,Z7366,Z3729,Z3729⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5484 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1977,(R Z6284 u111 111),Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6904 u83 83),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4022 u12 12),(R Z7563 u82 82),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4818 u12 12),(R Z7834 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5701,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2289 u106 106),(R Z6514 u88 88),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3326,(R (R Z7096 u83 83) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R (R Z5017 u42 42) u78 78) u106 106) u117 117),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6733 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3563,(R Z7223 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z736 71),Z5360,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z6126 u88 88),Z1818,Z1818⟩,⟨Z2828,(R (R Z6831 u68 68) u88 88),Z2828,Z2828⟩,⟨Z3786,(R (R Z7412 u83 83) u88 88),Z3786,Z3786⟩⟩,⟨⟨Z1088,(R (R Z5544 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6330,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6937,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4274 u42 42) u106 106),(R Z7617 u83 83),(R (R Z4274 u42 42) u106 106),(R (R Z4274 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R Z4867 u12 12) u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1487,(R (R Z5765 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6600,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3378,Z7138,Z3378,Z3378⟩⟩,⟨⟨Z576,(R (R Z5225 u42 42) u106 106),Z576,Z576⟩,⟨(R u1 Z1674 1),(R Z5984 u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R Z6756 u68 68),Z2630,Z2630⟩,⟨Z3610,Z7268,Z3610,Z3610⟩⟩,⟨⟨Z794,Z5419,Z794,Z794⟩,⟨(R u116 Z1847 116),(R Z6182 u83 83),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2872 u117 117),(R Z6862 u68 68),(R Z2872 u117 117),(R Z2872 u117 117)⟩,⟨Z3829,Z7469,Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5578,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u102 Z2068 102),(R Z6376 u82 82),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7003,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4506,Z7669,Z4506,Z4506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4566 u42 42) u106 106),(R Z7682 u111 111),(R u1 Z7 1)⟩,⟨Z1235,Z5586,Z1235,Z1235⟩,⟨Z2076,(R Z6386 u82 82),Z2076,Z2076⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7016,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4882 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1498,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1498,Z1498⟩,⟨Z2407,(R Z6618 u111 111),Z2407,Z2407⟩,⟨Z3388,Z7146,Z3388,Z3388⟩⟩,⟨⟨(R u92 Z588 92),Z5234,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1692 65),(R Z5998 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),(R (R Z6761 u68 68) u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,Z7274,Z3616,Z3616⟩⟩,⟨⟨(R Z806 u78 78),(R Z5427 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u116 Z1858 116),Z6200,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2877 u117 117),(R Z6868 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3839,(R Z7480 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4718 u117 117),Z7769,(R u65 Z31 65)⟩,⟨Z1282,Z5631,Z1282,Z1282⟩,⟨Z2198,(R Z6430 u83 83),Z2198,Z2198⟩,⟨(R (R Z3234 u61 61) u64 64),Z7052,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4938 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1566,(R (R Z5786 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u46 Z2458 46),(R Z6662 u111 111),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3469,Z7169,Z3469,Z3469⟩⟩,⟨⟨(R Z646 u78 78),(R Z5288 u117 117),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u102 Z1750 102),Z6038,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 Z2700 116),(R Z6788 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3663,Z7303,Z3663,Z3663⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5466 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1954 102),(R Z6250 u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2949 121),(R Z6890 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3884,(R Z7540 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4783 u12 12),(R Z7800 u111 111),(R u65 Z68 65)⟩,⟨(R u92 Z1370 92),(R (R (R Z5668 u42 42) u106 106) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2248,Z6478,Z2248,Z2248⟩,⟨(R u126 Z3305 126),Z7076,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R Z4978 u78 78),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1592,Z5837,Z1592,Z1592⟩,⟨(R Z2506 u110 110),(R (R Z6717 u68 68) u82 82),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3519,(R Z7199 u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z5324,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u3 3),Z6080,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6812 u68 68) u83 83),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3756,Z7379,Z3756,Z3756⟩⟩,⟨⟨Z1054,(R Z5505 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z6300 u83 83),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6913,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R (R Z4082 u42 42) u78 78) u106 106),(R Z7598 u83 83),(R (R (R Z4082 u42 42) u78 78) u106 106),(R (R (R Z4082 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4834 u12 12) u117 117),(R Z7850 u111 111),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u92 Z1443 92),(R (R Z5754 u42 42) u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 Z2297 46),(R Z6530 u88 88),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3339,(R Z7103 u83 83),Z3339,Z3339⟩⟩,⟨⟨Z526,(R Z5056 u78 78),Z526,Z526⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5962 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,(R Z6741 u68 68),Z2570,Z2570⟩,⟨Z3572,(R Z7241 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5376 u42 42) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1825,Z6142,Z1825,Z1825⟩,⟨Z2837,(R (R (R Z6836 u68 68) u88 88) u111 111),Z2837,Z2837⟩,⟨Z3805,Z7427,Z3805,Z3805⟩⟩,⟨⟨(R (R Z1123 u82 82) u88 88),(R (R Z5549 u42 42) u106 106),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2038,Z6348,Z2038,Z2038⟩,⟨(R u121 Z3055 121),(R Z6943 u111 111),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4392,(R Z7623 u83 83),Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4580 u42 42) u106 106),(R Z7705 u88 88),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u57 Z1245 57),Z5595,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),(R Z6400 u82 82),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3199 126),Z7023,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4902 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1535 126),(R (R Z5774 u42 42) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2414,Z6630,Z2414,Z2414⟩,⟨Z3417,Z7152,Z3417,Z3417⟩⟩,⟨⟨Z602,Z5250,Z602,Z602⟩,⟨(R u65 Z1700 65),(R Z6006 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2644 116),(R Z6772 u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3627,(R Z7280 u111 111),Z3627,Z3627⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5433 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1883,Z6208,Z1883,Z1883⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6873 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3860,(R (R Z7497 u82 82) u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4736 u12 12) u78 78),Z7777,Z35⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5643 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2219,(R (R Z6438 u83 83) u111 111),Z2219,Z2219⟩,⟨Z3259,Z7060,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z418 65),(R Z4950 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1577 u23 23),Z5809,(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u46 Z2467 46),Z6674,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3488,Z7182,Z3488,Z3488⟩⟩,⟨⟨Z651,Z5296,Z651,Z651⟩,⟨Z1765,(R Z6046 u82 82),Z1765,Z1765⟩,⟨(R u116 Z2704 116),(R (R (R Z6795 u68 68) u82 82) u88 88),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3670,(R Z7326 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R (R Z5470 u42 42) u106 106),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1963 102),Z6264,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3986 u12 12),(R Z7547 u82 82),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4799 u12 12),Z7818,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5673,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6498 u88 88),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3318,Z7081,Z3318,Z3318⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4992 u42 42) u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1598,(R Z5864 u117 117),Z1598,Z1598⟩,⟨(R u57 Z2515 57),(R Z6724 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3530,(R Z7210 u82 82),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),Z5337,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1805,(R Z6092 u111 111),Z1805,Z1805⟩,⟨(R u126 Z2813 126),(R (R Z6817 u68 68) u83 83),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3764,(R (R Z7398 u82 82) u83 83),Z3764,Z3764⟩⟩,⟨⟨(R Z1073 u117 117),Z5513,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),Z6316,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z6923,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4108 u78 78) u117 117),(R Z7606 u83 83),(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R (R Z4860 u12 12) u42 42) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5758 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z6574,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩,⟨⟨Z540,Z5205,Z540,Z540⟩,⟨(R u92 Z1644 92),(R Z5970 u68 68),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2589 116),(R (R Z6745 u68 68) u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3591,Z7258,Z3591,Z3591⟩⟩,⟨⟨Z774,(R (R Z5380 u42 42) u106 106),Z774,Z774⟩,⟨Z1833,(R Z6160 u111 111),Z1833,Z1833⟩,⟨(R Z2849 u23 23),(R Z6851 u68 68),(R Z2849 u23 23),(R Z2849 u23 23)⟩,⟨Z3821,(R Z7440 u88 88),Z3821,Z3821⟩⟩,⟨⟨(R Z1127 u82 82),Z5559,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z2054 u8 8) u38 38),(R (R Z6358 u82 82) u88 88),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u121 Z3059 121),(R Z6964 u83 83),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4432 u42 42) u106 106),(R Z7636 u88 88),(R (R Z4432 u42 42) u106 106),(R (R Z4432 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4602,(R Z7713 u88 88),(R u65 Z22 65)⟩,⟨(R u121 Z1268 121),(R (R Z5610 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z6414 u83 83),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),(R Z7040 u83 83),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4925 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,(R (R Z5778 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2423,Z6638,Z2423,Z2423⟩,⟨Z3427,Z7157,Z3427,Z3427⟩⟩,⟨⟨Z618,(R (R Z5270 u42 42) u106 106),Z618,Z618⟩,⟨Z1712,(R Z6014 u68 68),Z1712,Z1712⟩,⟨Z2656,(R (R Z6779 u68 68) u82 82),Z2656,Z2656⟩,⟨Z3641,(R Z7287 u111 111),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),Z5441,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z6224 u111 111),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨(R u116 Z2916 116),(R (R Z6878 u68 68) u111 111),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z3864,(R (R Z7515 u82 82) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u78 78),Z7783,(R u1 Z39 1)⟩,⟨Z1341,(R Z5649 u117 117),Z1341,Z1341⟩,⟨(R Z2236 u111 111),(R Z6450 u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3291 126),Z7064,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4954 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1581,(R Z5824 u117 117),Z1581,Z1581⟩,⟨Z2497,(R Z6690 u111 111),Z2497,Z2497⟩,⟨Z3495,(R Z7188 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z657,(R Z5307 u117 117),Z657,Z657⟩,⟨Z1773,Z6056,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6800 u68 68) u82 82),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3696,(R Z7347 u88 88),Z3696,Z3696⟩⟩,⟨⟨Z1032,Z5476,Z1032,Z1032⟩,⟨(R (R u102 Z1974 102) u110 110),Z6274,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R (R Z4010 u12 12) u42 42) u106 106),(R Z7553 u82 82),(R (R (R Z4010 u12 12) u42 42) u106 106),(R (R (R Z4010 u12 12) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z4812 u12 12),(R Z7824 u111 111),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5695,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2277,(R Z6506 u88 88),Z2277,Z2277⟩,⟨Z3322,(R Z7090 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z512,(R (R (R Z5014 u42 42) u78 78) u106 106),Z512,Z512⟩,⟨Z1603,(R Z5869 u117 117),Z1603,Z1603⟩,⟨(R u57 Z2524 57),(R (R Z6728 u68 68) u111 111),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3547,(R Z7220 u83 83),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,(R Z6114 u82 82),Z1815,Z1815⟩,⟨Z2825,(R Z6823 u68 68),Z2825,Z2825⟩,⟨Z3780,(R Z7404 u82 82),Z3780,Z3780⟩⟩,⟨⟨Z1077,(R (R Z5522 u42 42) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6324,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),Z6928,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4238 u117 117),(R Z7613 u83 83),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R (R Z4864 u12 12) u42 42) u106 106) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1481,(R (R Z5762 u42 42) u106 106),Z1481,Z1481⟩,⟨(R (R Z2345 u110 110) u111 111),Z6584,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3372,(R Z7122 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z545,Z5221,Z545,Z545⟩,⟨(R u1 Z1666 1),(R (R Z5978 u68 68) u83 83),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R (R Z6750 u68 68) u82 82),Z2625,Z2625⟩,⟨Z3606,Z7265,Z3606,Z3606⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5402,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R Z1844 u52 52),Z6176,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2860,(R Z6858 u68 68),Z2860,Z2860⟩,⟨Z3826,Z7463,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z1175 71),Z5565,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2059 102),(R Z6370 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6985 u88 88),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R (R Z4474 u42 42) u106 106),Z7661,(R (R Z4474 u42 42) u106 106),(R (R Z4474 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4648,(R Z7719 u88 88),(R u65 Z26 65)⟩,⟨(R u121 Z1276 121),(R (R Z5614 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),(R Z6422 u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3211,Z7046,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4933 u78 78) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1559,(R (R Z5782 u42 42) u106 106),Z1559,Z1559⟩,⟨Z2427,Z6652,Z2427,Z2427⟩,⟨Z3443,Z7162,Z3443,Z3443⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5274 u42 42) u106 106),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1735 u38 38),(R Z6026 u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6784 u68 68),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3649,Z7298,Z3649,Z3649⟩⟩,⟨⟨Z873,Z5452,Z873,Z873⟩,⟨(R u102 Z1902 102),(R Z6238 u82 82),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2941 57),Z6886,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3880,(R Z7533 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4776 u12 12),(R Z7791 u111 111),(R u1 Z43 1)⟩,⟨Z1361,(R (R Z5664 u42 42) u106 106),Z1361,Z1361⟩,⟨(R Z2240 u111 111),Z6466,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3301 126),(R Z7071 u88 88),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z440,(R Z4965 u78 78),Z440,Z440⟩,⟨Z1588,(R Z5832 u117 117),Z1588,Z1588⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6713 u68 68),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3503,Z7195,Z3503,Z3503⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5317 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1787 u3 3),Z6070,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2735,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2735,Z2735⟩,⟨Z3742,(R Z7367 u111 111),Z3742,Z3742⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5487,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4038 u12 12),(R Z7572 u83 83),(R Z4038 u12 12),(R Z4038 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4822 u12 12) u117 117),(R Z7837 u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5702 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2290 u106 106),(R Z6516 u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3327,(R Z7099 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z5018 u42 42) u78 78) u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1614,(R Z5954 u68 68),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R (R Z6734 u68 68) u82 82),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R (R Z7224 u83 83) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),Z5362,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z6128 u88 88),Z1819,Z1819⟩,⟨Z2830,(R (R Z6832 u68 68) u88 88),Z2830,Z2830⟩,⟨Z3787,(R Z7416 u83 83),Z3787,Z3787⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5545 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2024 u111 111),Z6332,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4278,(R Z7618 u83 83),Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4868 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1490,(R (R Z5766 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6602,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩,⟨⟨(R u92 Z578 92),Z5227,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u1 Z1675 1),(R (R Z5986 u68 68) u88 88),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2631,(R Z6757 u68 68),Z2631,Z2631⟩,⟨Z3611,(R Z7269 u111 111),Z3611,Z3611⟩⟩,⟨⟨Z802,(R (R Z5421 u42 42) u106 106),Z802,Z802⟩,⟨Z1849,(R Z6184 u83 83),Z1849,Z1849⟩,⟨(R Z2873 u117 117),(R Z6863 u68 68),(R Z2873 u117 117),(R Z2873 u117 117)⟩,⟨Z3830,Z7470,Z3830,Z3830⟩⟩,⟨⟨(R (R Z1204 u20 20) u23 23),Z5580,(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R u102 Z2069 102),(R Z6378 u82 82),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7005,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,⟨(R (R Z4554 u42 42) u106 106),Z7673,(R (R Z4554 u42 42) u106 106),(R (R Z4554 u42 42) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4570 u42 42) u106 106),(R Z7698 u88 88),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),(R (R Z5588 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2081,(R (R Z6390 u82 82) u111 111),Z2081,Z2081⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7017,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4885 u12 12) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1499,(R (R Z5771 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2409,(R Z6620 u111 111),Z2409,Z2409⟩,⟨Z3390,Z7147,Z3390,Z3390⟩⟩,⟨⟨(R u92 Z591 92),Z5235,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u65 Z1694 65),(R Z6000 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z6763 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3617,(R Z7275 u111 111),Z3617,Z3617⟩⟩,⟨⟨(R Z808 u78 78),Z5429,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u116 Z1861 116),Z6202,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2878,(R Z6869 u68 68),Z2878,Z2878⟩,⟨Z3854,(R Z7483 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4720 u117 117),Z7770,(R u65 Z32 65)⟩,⟨Z1288,Z5637,Z1288,Z1288⟩,⟨Z2204,(R Z6432 u83 83),Z2204,Z2204⟩,⟨Z3246,(R Z7055 u83 83),Z3246,Z3246⟩⟩,⟨⟨(R u1 Z404 1),(R Z4939 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1569,(R (R Z5787 u42 42) u106 106),Z1569,Z1569⟩,⟨Z2459,(R Z6664 u111 111),Z2459,Z2459⟩,⟨Z3470,Z7173,Z3470,Z3470⟩⟩,⟨⟨(R Z647 u78 78),Z5291,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u102 Z1751 102),Z6040,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6789 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3665,(R Z7313 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5467 u42 42) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1957 102),(R Z6252 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2950 121),Z6892,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3886,(R Z7542 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4784 u12 12),Z7808,(R u65 Z70 65)⟩,⟨(R u92 Z1373 92),(R (R Z5669 u42 42) u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2250,Z6480,Z2250,Z2250⟩,⟨(R u126 Z3306 126),Z7077,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4981 u42 42) u78 78) u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1594,Z5854,Z1594,Z1594⟩,⟨Z2507,(R Z6719 u68 68),Z2507,Z2507⟩,⟨Z3521,(R Z7207 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),Z5328,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1793,Z6082,Z1793,Z1793⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6813 u68 68) u83 83),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3757,Z7384,Z3757,Z3757⟩⟩,⟨⟨Z1060,Z5508,Z1060,Z1060⟩,⟨(R u7 Z1992 7),Z6304,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6914 u111 111),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R (R Z4084 u42 42) u78 78) u106 106),(R Z7599 u83 83),(R (R (R Z4084 u42 42) u78 78) u106 106),(R (R (R Z4084 u42 42) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4837 u12 12),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1447,(R (R Z5755 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u46 Z2299 46),(R Z6532 u88 88),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,(R Z7106 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z529,Z5194,Z529,Z529⟩,⟨(R u92 Z1633 92),(R Z5964 u68 68),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6742 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R Z7242 u88 88),Z3575,Z3575⟩⟩,⟨⟨Z758,(R (R Z5377 u42 42) u106 106),Z758,Z758⟩,⟨Z1827,Z6144,Z1827,Z1827⟩,⟨Z2839,(R Z6848 u68 68),Z2839,Z2839⟩,⟨Z3806,Z7428,Z3806,Z3806⟩⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R (R Z5550 u42 42) u106 106),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2047,(R (R Z6350 u82 82) u83 83),Z2047,Z2047⟩,⟨(R u121 Z3056 121),Z6945,(R u121 Z3056 121),(R u121 Z3056 121)⟩,⟨(R Z4406 u117 117),(R (R Z7624 u83 83) u111 111),(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4582 u42 42) u106 106),(R Z7706 u88 88),(R u65 Z19 65)⟩,⟨(R u57 Z1248 57),Z5597,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2099 57),(R Z6404 u83 83),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),(R Z7031 u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4922 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5775 u42 42) u106 106) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z6632,Z2415,Z2415⟩,⟨Z3422,Z7153,Z3422,Z3422⟩⟩,⟨⟨Z605,Z5257,Z605,Z605⟩,⟨(R u65 Z1701 65),(R Z6008 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2645 116),(R Z6773 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3632,Z7282,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),Z5435,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6212,Z1885,Z1885⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6874 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3861,(R (R Z7500 u82 82) u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4741 u12 12) u42 42) u78 78) u106 106),Z7778,(R u1 Z36 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5644,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2223,(R (R Z6440 u83 83) u111 111),Z2223,Z2223⟩,⟨(R Z3260 u111 111),Z7061,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4951 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1578 u23 23),Z5810,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u46 Z2469 46),(R Z6678 u111 111),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3489,Z7183,Z3489,Z3489⟩⟩,⟨⟨Z653,(R Z5303 u117 117),Z653,Z653⟩,⟨Z1768,(R Z6048 u82 82),Z1768,Z1768⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6797 u68 68) u82 82),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3689,Z7336,Z3689,Z3689⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5471 u42 42) u106 106),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u102 Z1966 102),Z6266,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2954 121),Z6896,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3990 u12 12),(R Z7548 u82 82),(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4800 u12 12),Z7819,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5685,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2273,(R Z6500 u88 88),Z2273,Z2273⟩,⟨Z3319,(R Z7087 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4998 u78 78) u117 117),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1600,(R Z5865 u117 117),Z1600,Z1600⟩,⟨(R u57 Z2518 57),(R Z6725 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R Z7211 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),Z5340,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1808,Z6098,Z1808,Z1808⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6818 u68 68) u88 88),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3775,(R Z7399 u82 82),Z3775,Z3775⟩⟩,⟨⟨(R Z1074 u117 117),(R Z5517 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),Z6318,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6924,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4214 u42 42) u106 106),(R Z7608 u83 83),(R (R Z4214 u42 42) u106 106),(R (R Z4214 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R Z4861 u12 12) u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5759 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2310,Z6576,Z2310,Z2310⟩,⟨Z3355,Z7114,Z3355,Z3355⟩⟩,⟨⟨Z541,Z5208,Z541,Z541⟩,⟨(R Z1656 u88 88),(R Z5972 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2598 116),(R Z6747 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3593,Z7259,Z3593,Z3593⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5381 u42 42) u106 106),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1836,Z6168,Z1836,Z1836⟩,⟨(R Z2850 u23 23),(R Z6852 u68 68),(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3822,Z7454,Z3822,Z3822⟩⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5561,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2055 u8 8),(R (R Z6360 u82 82) u88 88),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z3060 121),(R Z6965 u83 83),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4434,(R Z7637 u88 88),Z4434,Z4434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4610,(R Z7714 u88 88),(R u65 Z23 65)⟩,⟨(R u121 Z1270 121),(R (R Z5611 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),(R Z6416 u83 83),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z7041,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R (R Z4927 u42 42) u78 78) u106 106),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨Z1554,(R (R (R Z5779 u42 42) u106 106) u117 117),Z1554,Z1554⟩,⟨Z2424,(R Z6642 u111 111),Z2424,Z2424⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z5271 u42 42) u106 106),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1715,(R Z6016 u68 68),Z1715,Z1715⟩,⟨(R Z2665 u83 83),(R (R Z6780 u68 68) u83 83),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3642,Z7289,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5444 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1895 u5 5) u38 38),Z6232,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨(R u116 Z2921 116),(R Z6880 u68 68),(R u116 Z2921 116),(R u116 Z2921 116)⟩,⟨Z3866,(R (R Z7516 u82 82) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4747 u12 12) u78 78) u117 117),(R Z7784 u111 111),(R u1 Z40 1)⟩,⟨Z1355,Z5651,Z1355,Z1355⟩,⟨(R Z2237 u111 111),(R Z6452 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3292 126),(R Z7065 u111 111),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4956 u42 42) u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1582,(R Z5828 u117 117),Z1582,Z1582⟩,⟨Z2498,Z6698,Z2498,Z2498⟩,⟨Z3498,(R Z7191 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u46 Z659 46),(R Z5309 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1777,(R Z6058 u88 88),Z1777,Z1777⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z6801 u68 68) u82 82),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3703,(R Z7349 u88 88),Z3703,Z3703⟩⟩,⟨⟨Z1041,Z5480,Z1041,Z1041⟩,⟨(R (R u102 Z1975 102) u110 110),Z6276,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2958 121),Z6902,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4012 u12 12) u42 42) u106 106),(R (R Z7554 u82 82) u111 111),(R (R (R Z4012 u12 12) u42 42) u106 106),(R (R (R Z4012 u12 12) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4813 u12 12),(R Z7827 u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 Z1430 92),(R Z5698 u117 117),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2286,(R Z6508 u88 88),Z2286,Z2286⟩,⟨Z3323,(R (R Z7092 u82 82) u111 111),Z3323,Z3323⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R Z5015 u42 42) u78 78) u106 106),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1604,(R Z5870 u117 117),Z1604,Z1604⟩,⟨(R u121 Z2535 121),(R Z6731 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,(R Z7221 u83 83),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R Z5348 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1816,(R Z6118 u83 83),Z1816,Z1816⟩,⟨Z2826,(R Z6824 u68 68),Z2826,Z2826⟩,⟨Z3783,(R Z7405 u82 82),Z3783,Z3783⟩⟩,⟨⟨Z1079,(R (R Z5542 u42 42) u106 106),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6326,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3030 57),Z6931,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4240 u117 117),(R Z7614 u83 83),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4865 u12 12) u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1484,(R (R Z5763 u42 42) u106 106),Z1484,Z1484⟩,⟨(R Z2347 u111 111),Z6586,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3373,(R Z7123 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z573,Z5222,Z573,Z573⟩,⟨(R u1 Z1668 1),(R (R Z5980 u68 68) u83 83),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,(R (R Z6751 u68 68) u83 83),Z2626,Z2626⟩,⟨Z3608,Z7266,Z3608,Z3608⟩⟩,⟨⟨Z790,(R Z5414 u117 117),Z790,Z790⟩,⟨Z1845,(R Z6178 u82 82),Z1845,Z1845⟩,⟨Z2868,(R Z6859 u68 68),Z2868,Z2868⟩,⟨Z3827,(R Z7465 u111 111),Z3827,Z3827⟩⟩,⟨⟨(R (R Z1177 u83 83) u88 88),Z5571,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2064,(R Z6372 u82 82),Z2064,Z2064⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6986 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4476 u42 42) u106 106),Z7667,(R (R Z4476 u42 42) u106 106),(R (R Z4476 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4666,(R (R Z7720 u88 88) u111 111),(R u65 Z27 65)⟩,⟨(R u121 Z1277 121),(R (R Z5615 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z6424 u83 83),Z2189,Z2189⟩,⟨Z3231,Z7047,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z396 1),(R Z4934 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1560,(R (R (R Z5783 u42 42) u106 106) u117 117),Z1560,Z1560⟩,⟨Z2454,Z6654,Z2454,Z2454⟩,⟨Z3445,Z7163,Z3445,Z3445⟩⟩,⟨⟨Z637,(R (R Z5275 u42 42) u106 106),Z637,Z637⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6028 u68 68),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u116 Z2697 116),(R Z6785 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3651,Z7299,Z3651,Z3651⟩⟩,⟨⟨Z881,Z5453,Z881,Z881⟩,⟨(R Z1923 u117 117),(R Z6240 u82 82),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6887 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3881,(R Z7535 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4778 u12 12),Z7797,(R u1 Z44 1)⟩,⟨(R Z1363 u28 28),(R (R Z5665 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2241 u111 111),Z6468,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3302 126),Z7073,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z446,(R Z4966 u78 78),Z446,Z446⟩,⟨Z1589,(R Z5833 u117 117),Z1589,Z1589⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6714 u68 68),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩,⟨⟨(R u46 Z667 46),Z5319,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1788 u3 3),Z6074,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2738,(R (R Z6809 u68 68) u83 83),Z2738,Z2738⟩,⟨Z3749,Z7370,Z3749,Z3749⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z5490 u117 117),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u7 Z1984 7),(R Z6294 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6910,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4042 u12 12),(R (R Z7581 u83 83) u88 88),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨Z247,(R Z4825 u12 12),Z7839,Z247⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5704 u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R Z2292 u106 106),(R Z6518 u88 88),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3328,(R Z7100 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z522,(R (R (R Z5019 u42 42) u78 78) u106 106),Z522,Z522⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5956 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R (R Z6735 u68 68) u83 83),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,Z7232,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5373 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨Z2831,(R (R Z6833 u68 68) u88 88),Z2831,Z2831⟩,⟨Z3789,(R Z7417 u83 83),Z3789,Z3789⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R (R Z5546 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z6334,Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6939,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4306,(R Z7619 u83 83),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4869 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1495,(R (R Z5767 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6606,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3384,Z7140,Z3384,Z3384⟩⟩,⟨⟨Z579,Z5230,Z579,Z579⟩,⟨(R u1 Z1677 1),(R (R Z5988 u68 68) u88 88),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,(R Z6758 u68 68),Z2632,Z2632⟩,⟨Z3613,Z7271,Z3613,Z3613⟩⟩,⟨⟨Z803,Z5422,Z803,Z803⟩,⟨(R u116 Z1850 116),Z6188,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2874 u117 117),(R Z6864 u68 68),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3833,(R Z7471 u111 111),Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5581 u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R u102 Z2070 102),(R Z6380 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u116 (R u92 Z3115 92) 116),Z7008,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,⟨(R (R Z4560 u42 42) u106 106),Z7674,(R (R Z4560 u42 42) u106 106),(R (R Z4560 u42 42) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34176 ok34176)
