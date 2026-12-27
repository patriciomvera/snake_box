import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s20972 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869287847215148) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 1044917586049024008) (lf 22542605918217) (lf 22542605918217)) (lf 14698569923) (lf 3522845)) (node (node (lf 112710479093893) (lf 1008922876843917396) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388643) (lf 7969903243938975268876) (lf 12282388643) (lf 12282388643)) (lf 122610245066907) (lf 3441003)) (node (node (lf 10256777044239291965446) (lf 7896161332227578953792) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8338874188302428700867) (lf 1044943976341749798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266164902) (lf 1035927978913873974)) (node (node (lf 53330676293661) (lf 123159664394326) (lf 53330676293661) (lf 53330676293661)) (lf 1495239061920104516) (lf 2007219) (lf 7527091322972686172188))) (node (node (node (lf 1597587) (lf 9150449846254446313516) (lf 1597587) (lf 1597587)) (node (lf 15771984035) (lf 7969741112153366380552) (lf 15771984035) (lf 15771984035)) (lf 52232775721031) (lf 3277113)) (node (node (lf 1695879) (lf 1117012566435889242) (lf 1695879) (lf 1695879)) (node (lf 105015642841239) (lf 7305766419586253045782) (lf 105015642841239) (lf 105015642841239)) (lf 1008928926708973774) (lf 3408249)) (node (node (lf 87970997764232) (lf 9150666030031676768320) (lf 87970997764232) (lf 87970997764232)) (node (lf 1630279) (lf 8191246185913173721150) (lf 1630279) (lf 1630279)) (lf 131407411765419) (lf 1080980467862077524)) (node (node (lf 8265006124671624773776) (lf 1117015860944076896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5436465227) (lf 8121147495) (lf 9150548916650155622428))) (node (node (node (lf 13221666949) (lf 128654404042796) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 7969885227341442498568) (lf 15906218149) (lf 15906218149)) (lf 8191327264458147414166) (lf 3457357)) (node (node (lf 14027071633) (lf 15704948842) (lf 14027071633) (lf 14027071633)) (node (lf 171531867521064) (lf 1044953870872805398) (lf 171531867521064) (lf 171531867521064)) (lf 1013431976446263456) (lf 954848891969896476)) (node (node (lf 33537051025421) (lf 9150639015030982262860) (lf 33537051025421) (lf 33537051025421)) (node (lf 5436399625) (lf 7674755370644922777670) (lf 5436399625) (lf 5436399625)) (lf 132507192090855) (lf 131950455947364)) (node (node (lf 10773096719422698307588) (lf 136355146301546) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14966972615) (lf 136905708437736) (lf 981883686088294440))) (node (node (node (lf 106507) (lf 1008911881727639616) (lf 106507) (lf 106507)) (node (lf 16174817449) (lf 7453160222693544607756) (lf 16174817449) (lf 16174817449)) (lf 123709622509781) (lf 3318163)) (node (node (lf 12147925139) (lf 8265105215404137693238) (lf 12147925139) (lf 12147925139)) (node (lf 1581121) (lf 7305793448880598712356) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 954857688062918700)) (node (node (lf 6375612447) (lf 14227898452) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 1044953874765119568) (lf 120410282221763) (lf 120410282221763)) (lf 132507057856721) (lf 7822194192156302082076)) (node (node (lf 56628540153895) (lf 7231754255613330292744) (lf 56628540153895) (lf 56628540153895)) (lf 1080987069898670284) (lf 3227913) (lf 8855355982071061905448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926881885274156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 7674539163777948139528) (lf 128104447402149) (lf 128104447402149)) (lf 12544308436063486623812) (lf 3195173)) (node (node (lf 7526974222789667537028) (lf 1080980470881976404) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 99517816152213) (lf 1044926382947483668) (lf 99517816152213) (lf 99517816152213)) (lf 122060489179290) (lf 3375473)) (node (node (lf 118209782145171) (lf 9150539929242110165056) (lf 118209782145171) (lf 118209782145171)) (node (lf 6778626117) (lf 1044949473899970598) (lf 6778626117) (lf 6778626117)) (lf 136904835915945) (lf 963875882433953856)) (node (node (lf 123705863954589) (lf 9150621006130030886998) (lf 123705863954589) (lf 123705863954589)) (lf 130306155323595) (lf 1859795) (lf 7822284264148849655836))) (node (node (node (lf 1409359877) (lf 954857685714108460) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1044928581165465608) (lf 24741897609229) (lf 24741897609229)) (lf 103367511432038939215151174) (lf 3440961)) (node (node (lf 1140957193) (lf 1053965470187470944) (lf 1140957193) (lf 1140957193)) (node (lf 855784546461073558) (lf 7305793441184017317910) (lf 855784546461073558) (lf 855784546461073558)) (lf 1008928926440472734) (lf 3506553)) (node (node (lf 118757994430600) (lf 8634031101774372962380) (lf 118757994430600) (lf 118757994430600)) (node (lf 127007486173379) (lf 1044953873557159998) (lf 127007486173379) (lf 127007486173379)) (lf 1071986469458493610) (lf 117656804687958)) (node (node (lf 11208532131) (lf 9150639026026098540640) (lf 11208532131) (lf 11208532131)) (lf 5302214727) (lf 7986798647) (lf 10469802012))) (node (node (node (lf 188423) (lf 954863188640956470) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 7674755336560062316552) (lf 4228243499) (lf 4228243499)) (lf 9076798001593970114710) (lf 3424597)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (node (lf 12752076954) (lf 7674737332057157451802) (lf 12752076954) (lf 12752076954)) (lf 7181475939) (lf 1080949681536499740)) (node (node (lf 10478020865789331144716) (lf 8265105231896812109908) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5973254153) (lf 8191291226307494019142) (lf 5973254153) (lf 5973254153)) (lf 131957436268774) (lf 1080990363466727526)) (node (node (lf 99517413531813) (lf 882782501033508876) (lf 99517413531813) (lf 99517413531813)) (lf 1712209) (lf 1007723) (lf 1053941280126353448))) (node (node (node (lf 1155211) (lf 1116998272784728128) (lf 1155211) (lf 1155211)) (node (lf 131954281644200) (lf 7674566187574735667212) (lf 131954281644200) (lf 131954281644200)) (lf 15101272279) (lf 3490145)) (node (node (lf 12147990677) (lf 117659958689846) (lf 12147990677) (lf 12147990677)) (node (lf 12953567392) (lf 7305766428382346068006) (lf 12953567392) (lf 12953567392)) (lf 13208400242012120989734) (lf 116560313245780)) (node (node (lf 6375596055) (lf 9150639019429028773972) (lf 6375596055) (lf 6375596055)) (node (lf 129206509461699) (lf 1044957173836922968) (lf 129206509461699) (lf 129206509461699)) (lf 1085498367919587536) (lf 94568469331996)) (node (node (lf 88859811120685952352403462) (lf 1044912088490803208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1080987069898653840) (lf 3162383) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 12081004588) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 7305631303900850290696) (lf 15637749925) (lf 15637749925)) (lf 12544308436063486509076) (lf 3260711)) (node (node (lf 81605370723245044590002182) (lf 1008923976355545174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 134152566636692) (lf 1044953870738587668) (lf 134152566636692) (lf 134152566636692)) (lf 12913153249393488019486) (lf 3482023)) (node (node (lf 14563860629) (lf 9150566950839874437184) (lf 14563860629) (lf 14563860629)) (node (lf 117111747289283) (lf 1044942877098541098) (lf 117111747289283) (lf 117111747289283)) (lf 131957033582760) (lf 1080969472745799744)) (node (node (lf 12953329821) (lf 131955757547606) (lf 12953329821) (lf 12953329821)) (lf 114912724033677) (lf 2007157) (lf 105563585773596))) (node (node (node (lf 9463472261) (lf 963864884968865836) (lf 9463472261) (lf 9463472261)) (node (lf 1351112876580225036) (lf 1044939576281907208) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 122610110881991) (lf 3211591)) (node (node (lf 5435957257) (lf 126455917625444) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220062870) (lf 8191237156723686408214) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457315920) (lf 3391869)) (node (node (lf 10537361555) (lf 8265105227498765598796) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 1044946177378304068) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726093) (lf 1117012563415990362)) (node (node (lf 11476983971) (lf 136354475212896) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 16712130743) (lf 136349911810076))) (node (node (node (lf 1237127) (lf 1053942380443287606) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 8191291192222633558024) (lf 7449600047) (lf 7449600047)) (lf 66526426882133) (lf 3424599)) (node (node (lf 14161191059) (lf 7896161326730020814902) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 1044926383752790048) (lf 4094009373) (lf 4094009373)) (lf 15504007331) (lf 963862688294420520)) (node (node (lf 720662262378037388) (lf 117661971955796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1477229061658411016) (lf 8781623065464292442182) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 131407344877774) (lf 16644104312)) (node (node (lf 6641602578041397330052) (lf 134705745018918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7584096337) (lf 208915397509180) (lf 100066832859176))) (node (node (node (lf 1155085) (lf 1008918478797406284) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7231889365801174908940) (lf 1466419) (lf 1466419)) (lf 16711885013) (lf 3424613)) (node (node (lf 14295670933) (lf 1035927976699265078) (lf 14295670933) (lf 14295670933)) (node (lf 13624713411) (lf 7305793449980110340134) (lf 13624713411) (lf 13624713411)) (lf 131407143526599) (lf 1474567)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (lf 8634058124478226456714) (lf 974931) (lf 981883685282988060)) (node (node (lf 127005875298467) (lf 1044916486537379848) (lf 127005875298467) (lf 127005875298467)) (lf 6107619411) (lf 3195157) (lf 11275108392)))) (node (node (node (node (lf 1204363) (lf 7527136367765052981292) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1044925282630533128) (lf 1400875) (lf 1400875)) (lf 1098997070630109332) (lf 3522861)) (node (node (lf 1695889) (lf 1117010367412633686) (lf 1695889) (lf 1695889)) (node (lf 4228309015) (lf 7305658333195195957270) (lf 4228309015) (lf 4228309015)) (lf 123710025162959) (lf 3424627)) (node (node (lf 10805747849) (lf 12885721152) (lf 10805747849) (lf 10805747849)) (node (lf 112163408068740) (lf 1071984266072408106) (lf 112163408068740) (lf 112163408068740)) (lf 1925227) (lf 963886877550231636)) (node (node (lf 123708011454621) (lf 128657491050586) (lf 123708011454621) (lf 123708011454621)) (lf 1062963875027697804) (lf 2040053) (lf 116558702215196))) (node (node (node (lf 10000375941) (lf 1053936877919043628) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 7969876220142187741192) (lf 11611234445) (lf 11611234445)) (lf 119311441649815) (lf 3195211)) (node (node (lf 14026940557) (lf 1080990366486626406) (lf 14026940557) (lf 14026940557)) (node (lf 8120705065) (lf 8191246163922941165590) (lf 8120705065) (lf 8120705065)) (lf 123710025113761) (lf 3506557)) (node (node (lf 8043492070650799079562) (lf 1035940071327170636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5436399685) (lf 8191327254005001420868) (lf 5436399685) (lf 5436399685)) (lf 15906480301) (lf 1080987064931844192)) (node (node (lf 15235113123) (lf 16107044964) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 1117028512710705334) (lf 864790095776448552))) (node (node (node (lf 9740061023700435124228) (lf 918839889180065856) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953428113) (lf 1044957168468213768) (lf 12953428113) (lf 12953428113)) (lf 6510288981) (lf 3440987)) (node (node (lf 14161240211) (lf 8634031089679745056822) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 1044953871543894048) (lf 12953575583) (lf 12953575583)) (lf 1603345245797105732) (lf 1080956278606266408)) (node (node (lf 87971467526284) (lf 8855446078252865290324) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291179273090748661770) (lf 1044949476315889738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 24696987728) (lf 7084306414808068325404)) (node (node (lf 810742502000967812) (lf 127557845344344) (lf 810742502000967812) (lf 810742502000967812)) (lf 132506252353741) (lf 3416479) (lf 7822338313941447966760))) (node (node (node (lf 112709673787525) (lf 1080976072835465292) (lf 112709673787525) (lf 112709673787525)) (node (lf 1482931) (lf 7674728317161321299980) (lf 1482931) (lf 1482931)) (lf 52232909840411) (lf 3359079)) (node (node (lf 7822230220957683957892) (lf 131953610063926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161600707) (lf 1044942876830105638) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266394310) (lf 954863185621057590)) (node (node (lf 12819095703) (lf 119861129461846) (lf 12819095703) (lf 12819095703)) (lf 44535388921925) (lf 111830139851395718072385586) (lf 1053941279321047068)) (node (node (lf 1035927981128999046) (lf 7305586267904576503816) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14295916691) (lf 3277079) (lf 136350717116456))))) (node (node (node (node (node (lf 286725) (lf 981883686356729900) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 5903651732698609958920) (lf 2751782921) (lf 2751782921)) (lf 14698569875) (lf 3178785)) (node (node (lf 112711552835717) (lf 116560312959060) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 1044949472155140108) (lf 12282388627) (lf 12282388627)) (lf 120410684874907) (lf 3457387)) (node (node (lf 12282159251) (lf 954868680830386240) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 1044946175365038118) (lf 1613893) (lf 1613893)) (lf 9076870067985174806694) (lf 1080963975187660854)) (node (node (lf 10625612834976808796176) (lf 1053959967663226966) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1495237412451287052) (lf 2023651) (lf 7822239228152575868956))) (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (node (lf 1053936882281627786) (lf 8191102041038283653128) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 52232775720983) (lf 3309881)) (node (node (lf 1695903) (lf 14631207002) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 7969849206241004863510) (lf 100617327796375) (lf 100617327796375)) (lf 8265145767599913156766) (lf 3424633)) (node (node (lf 118757994446996) (lf 131954281152576) (lf 118757994446996) (lf 118757994446996)) (node (lf 6912925767) (lf 1044943977952362558) (lf 6912925767) (lf 6912925767)) (lf 129207851638955) (lf 1117009264881107028)) (node (node (lf 1335331) (lf 8634112177562782056544) (lf 1335331) (lf 1335331)) (lf 5436465223) (lf 8121147479) (lf 9150593952646429409308))) (node (node (node (lf 13221798021) (lf 136350985551916) (lf 13221798021) (lf 13221798021)) (node (lf 15906218125) (lf 8191246156226359771144) (lf 15906218125) (lf 15906218125)) (lf 9076798002144061571222) (lf 3490125)) (node (node (lf 1712273) (lf 1117024661063794800) (lf 1712273) (lf 1712273)) (node (lf 12819194011) (lf 1071984264730230806) (lf 12819194011) (lf 12819194011)) (lf 123709555343520) (lf 963856091224653852)) (node (node (lf 18143888187405) (lf 128656551526476) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973270537) (lf 8191264204709729747014) (lf 5973270537) (lf 5973270537)) (lf 132507192090831) (lf 136348502524004)) (node (node (lf 95119098552483) (lf 136355548954736) (lf 95119098552483) (lf 95119098552483)) (lf 16040714439) (lf 136905708437720) (lf 1008905283852566568))) (node (node (node (lf 221195) (lf 1035933479491911744) (lf 221195) (lf 221195)) (node (lf 16174620817) (lf 7674521151578461880332) (lf 16174620817) (lf 16174620817)) (lf 136903762043093) (lf 3375457)) (node (node (lf 14295408787) (lf 963870382527004726) (lf 14295408787) (lf 14295408787)) (node (lf 4362575905) (lf 1044943976207532068) (lf 4362575905) (lf 4362575905)) (lf 61029808136231) (lf 1080958477629521964)) (node (node (lf 2080595991) (lf 8634112170965712289876) (lf 2080595991) (lf 2080595991)) (node (lf 129206375243971) (lf 1044957173300052048) (lf 129206375243971) (lf 129206375243971)) (lf 16175177961) (lf 774704904525938716)) (node (node (lf 56628540203047) (lf 7305541231908302716936) (lf 56628540203047) (lf 56628540203047)) (lf 1008921229322190992) (lf 3260681) (lf 9150503887250951602216)))) (node (node (node (node (lf 1106053) (lf 1053941280394788908) (lf 1106053) (lf 1106053)) (node (lf 11342766217) (lf 1044919785072312328) (lf 11342766217) (lf 11342766217)) (lf 12544308436063486623764) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 1117009267901005908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134152566751396) (lf 7305793440084505690132) (lf 134152566751396) (lf 134152566751396)) (lf 120410617757850) (lf 3408241)) (node (node (lf 7896026205551422750854) (lf 116561118134336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6778691653) (lf 1044953871946547238) (lf 6778691653) (lf 6778691653)) (lf 136905372803241) (lf 1008911878707740736)) (node (node (lf 12953329823) (lf 126458199326806) (lf 12953329823) (lf 12953329823)) (lf 112713566560397) (lf 1859763) (lf 864776897073512476))) (node (node (node (lf 4630585349) (lf 8634031084182186917932) (lf 4630585349) (lf 4630585349)) (node (lf 33538124898317) (lf 7305766411889671651336) (lf 33538124898317) (lf 33538124898317)) (lf 103367511432038939215151126) (lf 3522881)) (node (node (lf 2214731789) (lf 1080987067951743072) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161190) (lf 7453367393773962166294) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1004422578034032798) (lf 3187075)) (node (node (lf 1269787) (lf 8855392030659290234956) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 7674737355146901635140) (lf 127008023044291) (lf 127008023044291)) (lf 1062978719843958954) (lf 1035945571099918422)) (node (node (lf 11476967587) (lf 128657893703776) (lf 11476967587) (lf 11476967587)) (lf 6375989323) (lf 7986667575) (lf 9150638988642703196188))) (node (node (node (lf 319495) (lf 963870387895713846) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 8191264170624869285896) (lf 7449468971) (lf 7449468971)) (lf 1777753) (lf 3473749)) (node (node (lf 10134659219) (lf 7822338321638029361206) (lf 10134659219) (lf 10134659219)) (node (lf 11946770586) (lf 1044943975536443418) (lf 11946770586) (lf 11946770586)) (lf 7181492323) (lf 98967321894952)) (node (node (lf 88521223397525) (lf 963886875201421396) (lf 88521223397525) (lf 88521223397525)) (node (lf 5973352457) (lf 1044949476047454278) (lf 5973352457) (lf 5973352457)) (lf 1080995317913796814) (lf 15436144742)) (node (node (lf 95119098552453) (lf 1103500665357533196) (lf 95119098552453) (lf 95119098552453)) (lf 6510223437) (lf 1007707) (lf 1080962877890625576))) (node (node (node (lf 1269899) (lf 12886376512) (lf 1269899) (lf 1269899)) (node (lf 131952939434128) (lf 1044923083875680268) (lf 131952939434128) (lf 131952939434128)) (lf 16711885015) (lf 3514795)) (node (node (lf 14295474325) (lf 119858981978166) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 7969849215037097885734) (lf 1597507) (lf 1597507)) (lf 131407277777123) (lf 117659824906326)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (node (lf 129207314768067) (lf 1071984269159415896) (lf 129207314768067) (lf 129207314768067)) (lf 974965) (lf 864790094971142172)) (node (node (lf 100616656707747) (lf 7231790284410349322248) (lf 100616656707747) (lf 100616656707747)) (lf 1728595) (lf 3211535) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 7822239236948668891180) (lf 1597573) (lf 1597573)) (node (lf 128104447385737) (lf 7674566185375712411656) (lf 128104447385737) (lf 128104447385737)) (lf 119311307530437) (lf 3309863)) (node (node (lf 1187979) (lf 117659824586838) (lf 1187979) (lf 1187979)) (node (lf 1499191) (lf 1044923084546768918) (lf 1499191) (lf 1499191)) (lf 123710025195735) (lf 3506545)) (node (node (lf 10805764233) (lf 119859653066816) (lf 10805764233) (lf 10805764233)) (node (lf 117111747289221) (lf 1044943976610185258) (lf 117111747289221) (lf 117111747289221)) (lf 136355080093864) (lf 12886007872)) (node (node (lf 15100813469) (lf 136353804124246) (lf 15100813469) (lf 15100813469)) (lf 130306155323533) (lf 991349) (lf 954848889621086236))) (node (node (node (lf 10000343173) (lf 8634058105779951190060) (lf 10000343173) (lf 10000343173)) (node (lf 11068316684945203691532) (lf 7305793433487435923464) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 135804653084887) (lf 3408201)) (node (node (lf 9731940489) (lf 128654940913764) (lf 9731940489) (lf 9731940489)) (node (lf 4362526761) (lf 1044942875756363798) (lf 4362526761) (lf 4362526761)) (lf 1585320401457315872) (lf 3416479)) (node (node (lf 14698127515) (lf 117661435084876) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575395639430) (lf 7969930296323065118788) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726061) (lf 14630838362)) (node (node (lf 12013854883) (lf 15435874404) (lf 12013854883) (lf 12013854883)) (lf 14027448523) (lf 16577781975) (lf 810742502201327656))) (node (node (node (lf 1368199) (lf 1080963978207559734) (lf 1368199) (lf 1368199)) (node (lf 12953428137) (lf 1044949471886704648) (lf 12953428137) (lf 12953428137)) (lf 6510288983) (lf 3473751)) (node (node (lf 10403111059) (lf 8265096208204882935862) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 1044942876427452448) (lf 1564735) (lf 1564735)) (lf 15772442819) (lf 1008898684568207400)) (node (node (lf 87971467575444) (lf 9150566961834990714964) (lf 87971467575444) (lf 87971467575444)) (node (lf 1663051) (lf 1044957172628963398) (lf 1663051) (lf 1663051)) (lf 202317723713616) (lf 16644137080)) (node (node (lf 810742502202319010) (lf 127556503167044) (lf 810742502202319010) (lf 810742502202319010)) (lf 123709085573325) (lf 1999084) (lf 7822284270745919422504))) (node (node (node (lf 42334217805837) (lf 112162266447948) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691405347) (lf 7453250294686092181516) (lf 3691405347) (lf 3691405347)) (lf 16711950553) (lf 3457381)) (node (node (lf 117108525670533) (lf 1116992771199893558) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 7674728331454972461094) (lf 14161584323) (lf 14161584323)) (lf 127008828350631) (lf 1474695)) (node (node (lf 10671579287) (lf 8634058128869695373398) (lf 10671579287) (lf 10671579287)) (lf 8634058123378647646346) (lf 1007715) (lf 1008905283047260188)) (node (node (lf 819747502366670982) (lf 5682272789415183171592) (lf 819747502366670982) (lf 819747502366670982)) (lf 14430150867) (lf 3277077) (lf 8634112146776456478760)))) (node (node (node (node (lf 1335435) (lf 7822284272944942678060) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 7231871349203642138632) (lf 11611234467) (lf 11611234467)) (lf 1098995421161226388) (lf 3178809)) (node (node (lf 1302667) (lf 14362771542) (lf 1302667) (lf 1302667)) (node (lf 3691307031) (lf 7969741119849947774998) (lf 3691307031) (lf 3691307031)) (lf 123710025162911) (lf 3506547)) (node (node (lf 14563942549) (lf 9150620994035402981440) (lf 14563942549) (lf 14563942549)) (node (lf 116561454579844) (lf 1044942878440718398) (lf 116561454579844) (lf 116561454579844)) (lf 61030076604459) (lf 1008922873824018516)) (node (node (lf 12953329809) (lf 131956025983066) (lf 12953329809) (lf 12953329809)) (lf 1062962225558880396) (lf 2007253) (lf 8265105201110486532124))) (node (node (node (lf 11074117765) (lf 1116987273641754668) (lf 11074117765) (lf 11074117765)) (node (lf 15906218155) (lf 8191237149027105013768) (lf 15906218155) (lf 15906218155)) (lf 118211661586583) (lf 3244363)) (node (node (lf 1187977) (lf 1117019163505655910) (lf 1187977) (lf 1187977)) (node (lf 171528109342760) (lf 7674755344256643710998) (lf 171528109342760) (lf 171528109342760)) (lf 123709958062288) (lf 3539325)) (node (node (lf 1286173) (lf 13691027532) (lf 1286173) (lf 1286173)) (node (lf 5973270597) (lf 1044953873959813188) (lf 5973270597) (lf 5973270597)) (lf 1080994218401956012) (lf 1117015861950873696)) (node (node (lf 8338730055520019054755) (lf 16643981412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893198023) (lf 2039929) (lf 918833291304992808))) (node (node (node (lf 11342520453) (lf 954868686199095360) (lf 11342520453) (lf 11342520453)) (node (lf 16174817453) (lf 1071984263790706696) (lf 16174817453) (lf 16174817453)) (lf 66526963769429) (lf 3473755)) (node (node (lf 1220629) (lf 8855392018564662329398) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 1071984265401319456) (lf 106115691372703) (lf 106115691372703)) (lf 1603345245797105700) (lf 1116985075625295912)) (node (node (lf 1302559) (lf 9150593983432754987092) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 1044953874362466378) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175194349) (lf 92369446043676)) (node (node (lf 810742502202318980) (lf 5534653800828964536328) (lf 810742502202318980) (lf 810742502202318980)) (lf 123709085556881) (lf 3482023) (lf 7896125290236420390952))) (node (node (node (lf 95118293082253) (lf 1117004869854494796) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170915) (lf 1044942875085275148) (lf 12148170915) (lf 12148170915)) (lf 12765696389844703002698) (lf 3457383)) (node (node (lf 1237015) (lf 136351656640566) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 7674737338654227218470) (lf 15235342531) (lf 15235342531)) (lf 9076870068535266394278) (lf 963870384875814966)) (node (node (lf 14966579351) (lf 8634085150467459645526) (lf 14966579351) (lf 14966579351)) (lf 44535388921869) (lf 2023669) (lf 1080962877085319196)) (node (node (lf 1035927981061849222) (lf 7674521149379438624776) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698602707) (lf 3293463) (lf 864790096044884012))))) (node (node (node (node (node (lf 286739) (lf 1008905284121002028) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 7305604282303086018568) (lf 2751766537) (lf 2751766537)) (lf 8043744303020015894674) (lf 3211553)) (node (node (lf 112711552966797) (lf 1035944474608189524) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466531) (lf 1044953870201716748) (lf 1466531) (lf 1466531)) (lf 122060489244874) (lf 3506539)) (node (node (lf 12282224791) (lf 8486457142587358347328) (lf 12282224791) (lf 12282224791)) (node (lf 55531042021443) (lf 7969930279830390702118) (lf 55531042021443) (lf 55531042021443)) (lf 136905372803303) (lf 12214919222)) (node (node (lf 10625756967207516225552) (lf 1117010363385938006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1495239061920055308) (lf 2023635) (lf 7896026204447548293148))) (node (node (node (lf 7158066364012550996100) (lf 9150503889449974857772) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1044926382142177288) (lf 1417261) (lf 1417261)) (lf 48934106488855) (lf 3244351)) (node (node (lf 927828394321723526) (lf 123157382725728) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642742935) (lf 8191210135125922136086) (lf 105015642742935) (lf 105015642742935)) (lf 1008928926708973726) (lf 3449251)) (node (node (lf 118757323341960) (lf 136352327729216) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217821735768159698950) (lf 7969930293024530235454) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071986469458690250) (lf 14228185172)) (node (node (lf 2617548835) (lf 9150621011627589025888) (lf 2617548835) (lf 2617548835)) (lf 6376005711) (lf 8121147447) (lf 123155772080156))) (node (node (node (lf 7231862348606289805445) (lf 864791196093382710) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 1044943974328483848) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 9076770979996205891734) (lf 3375445)) (node (node (lf 1543675923) (lf 16107602032) (lf 1543675923) (lf 1543675923)) (node (lf 12752142506) (lf 1044926383350136858) (lf 12752142506) (lf 12752142506)) (lf 1859683) (lf 85770967482396)) (node (node (lf 10478020867438799962132) (lf 9150666036628746534988) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5973352517) (lf 1044946177512521798) (lf 5973352517) (lf 5973352517)) (lf 132507192058063) (lf 1106020)) (node (node (lf 99517145063587) (lf 1103500665089097736) (lf 99517145063587) (lf 99517145063587)) (lf 16040845519) (lf 1121531563521933528) (lf 98967321608232))) (node (node (node (lf 352267) (lf 1053947878001426496) (lf 352267) (lf 352267)) (node (lf 16174817425) (lf 1044917586317459468) (lf 16174817425) (lf 16174817425)) (lf 14564384981) (lf 3408225)) (node (node (lf 117110136283283) (lf 8634040096878999814198) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441187619047702560) (lf 1044953871812329508) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 13208400242012121219142) (lf 1116987274648551468)) (node (node (lf 6375596059) (lf 9150621005030519259220) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 8781650092559614853200) (lf 129207314784459) (lf 129207314784459)) (lf 16175177937) (lf 8855211860285916020764)) (node (node (lf 88858040197222780681601030) (lf 7453115184498247565320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1080978823360118928) (lf 3293449) (lf 954855486690852904)))) (node (node (node (node (lf 1138821) (lf 1080962878159061036) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 6125039683181291503624) (lf 128104447402121) (lf 128104447402121)) (lf 102762974708232082422267924) (lf 3211559)) (node (node (lf 7527046286980976582794) (lf 14228553812) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134152566751380) (lf 7674728321559367811092) (lf 134152566751380) (lf 134152566751380)) (lf 1826911) (lf 3441009)) (node (node (lf 10805764245) (lf 8265105220901695832128) (lf 10805764245) (lf 10805764245)) (node (lf 55531042086981) (lf 1044957170481479718) (lf 55531042086981) (lf 55531042086981)) (lf 136355549880550) (lf 105562176782400)) (node (node (lf 15100813471) (lf 9150639020528540401750) (lf 15100813471) (lf 15100813471)) (lf 130305886871693) (lf 1728691) (lf 8855301932278463594524))) (node (node (node (lf 1409392645) (lf 9150539918246993887276) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 7674701293364533772296) (lf 33538124849165) (lf 33538124849165)) (lf 103367511405016791359471638) (lf 3547567)) (node (node (lf 5435957261) (lf 1117015864970772576) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161174) (lf 7674728322658879438870) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843297) (lf 3219847)) (node (node (lf 10404368998033136959498) (lf 9150539935839179931724) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127008023109831) (lf 7969885260326791331908) (lf 127008023109831) (lf 127008023109831)) (lf 1071985919098699946) (lf 1080981567373705302)) (node (node (lf 12013838499) (lf 9150666047623862812768) (lf 12013838499) (lf 12013838499)) (lf 7449731147) (lf 16712130791) (lf 128653330300956))) (node (node (node (lf 581639) (lf 100067638542390) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1044946173351772168) (lf 4228243495) (lf 4228243495)) (lf 53332287348821) (lf 3490133)) (node (node (lf 10403094675) (lf 918834386253217846) (lf 10403094675) (lf 10403094675)) (node (lf 4362575917) (lf 1044953871141240858) (lf 4362575917) (lf 4362575917)) (lf 15772475619) (lf 819747500218302504)) (node (node (lf 88521223397517) (lf 8634040113371674230868) (lf 88521223397517) (lf 88521223397517)) (node (lf 1477229061658427460) (lf 8191327255104513048646) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 131957436268750) (lf 1117021359509012586)) (node (node (lf 99517145063557) (lf 134705744805900) (lf 99517145063557) (lf 99517145063557)) (lf 7583965261) (lf 1007677) (lf 1116991674909655080))) (node (node (node (lf 1400971) (lf 954875283268862028) (lf 1400971) (lf 1400971)) (node (lf 131954281644176) (lf 1044925282898968588) (lf 131954281644176) (lf 131954281644176)) (lf 136904298930389) (lf 3375461)) (node (node (lf 12147925125) (lf 1008906378800791606) (lf 12147925125) (lf 12147925125)) (node (lf 5033746499) (lf 8191210143922015158310) (lf 5033746499) (lf 5033746499)) (lf 135805324288199) (lf 123157383045216)) (node (node (lf 10805829783) (lf 9150666041026793046100) (lf 10805829783) (lf 10805829783)) (node (lf 8043708269824413548682) (lf 1071984269562069086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007735) (lf 918833290499686428)) (node (node (lf 127004935774371) (lf 7305577260705321746440) (lf 127004935774371) (lf 127004935774371)) (lf 5839167571) (lf 3244303) (lf 119858042454056)))) (node (node (node (node (lf 1335431) (lf 7896026213243641315372) (lf 1335431) (lf 1335431)) (node (lf 15637749897) (lf 1044923083607244808) (lf 15637749897) (lf 15637749897)) (lf 119311307415701) (lf 3375405)) (node (node (lf 1187975) (lf 1035945574119817302) (lf 1187975) (lf 1187975)) (node (lf 3691405335) (lf 7231862349700968775702) (lf 3691405335) (lf 3691405335)) (lf 123710025195727) (lf 3359091)) (node (node (lf 14563942551) (lf 123158187999296) (lf 14563942551) (lf 14563942551)) (node (lf 116561924366530) (lf 1044953872214982698) (lf 116561924366530) (lf 116561924366530)) (lf 1117024664621465768) (lf 1035940073541779532)) (node (node (lf 106113677893777) (lf 126458467762266) (lf 106113677893777) (lf 106113677893777)) (lf 1062963875027697860) (lf 958565) (lf 8634031075386093895708))) (node (node (node (lf 11074084997) (lf 9150566939844758159404) (lf 11074084997) (lf 11074084997)) (node (lf 1351112876580175884) (lf 7453367386077380771848) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 122610110881943) (lf 3457353)) (node (node (lf 10805715085) (lf 136351522422884) (lf 10805715085) (lf 10805715085)) (node (lf 8120705079) (lf 7674737329858134196246) (lf 8120705079) (lf 8120705079)) (lf 1585320401054597152) (lf 3441021)) (node (node (lf 14698143899) (lf 9150566957436944203852) (lf 14698143899) (lf 14698143899)) (node (lf 1035945575865442438) (lf 8191291225207982391364) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175177933) (lf 123154362826848)) (node (node (lf 15235080355) (lf 1117021358502264932) (lf 15235080355) (lf 15235080355)) (lf 14027448519) (lf 16577781943) (lf 7084324435803647606824))) (node (node (node (lf 1630343) (lf 1116992775226589238) (lf 1630343) (lf 1630343)) (node (lf 11611218065) (lf 8191327221019652587528) (lf 11611218065) (lf 11611218065)) (lf 66526963769431) (lf 3359067)) (node (node (lf 12013723795) (lf 954863183272247350) (lf 12013723795) (lf 12013723795)) (node (lf 11732417495893667069982) (lf 1044943975939096608) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15772442787) (lf 92368037249064)) (node (node (lf 87971467575436) (lf 119860995244116) (lf 87971467575436) (lf 87971467575436)) (node (lf 58829979623499) (lf 1071984267951456326) (lf 58829979623499) (lf 58829979623499)) (lf 24696987758) (lf 6346436651858344083484)) (node (node (lf 774711505958748292) (lf 127557308473424) (lf 774711505958748292) (lf 774711505958748292)) (lf 132505178595533) (lf 3227907) (lf 7896071247040891846696))) (node (node (node (lf 80999653353768227677749252) (lf 1035940076561678412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405331) (lf 7674611223571009454092) (lf 3691405331) (lf 3691405331)) (lf 1117015867454570708) (lf 3506533)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (node (lf 15235326147) (lf 7969876236634862157862) (lf 15235326147) (lf 15235326147)) (lf 135805726941383) (lf 1474571)) (node (node (lf 12819095707) (lf 8855419057754612645974) (lf 12819095707) (lf 12819095707)) (lf 8634058124478159274122) (lf 1007699) (lf 98966516301852)) (node (node (lf 1035920284480454790) (lf 5903633718300100444168) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14698586323) (lf 3162391) (lf 128654135607336)))) (node (node (node (node (lf 1597579) (lf 864785693166534700) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 7305658325498614562824) (lf 129204227498147) (lf 129204227498147)) (lf 1098997070629994644) (lf 3211577)) (node (node (lf 1695883) (lf 1035947773143072858) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 8191102048734865047574) (lf 34638307581975) (lf 34638307581975)) (lf 122610245099727) (lf 3252619)) (node (node (lf 14563844233) (lf 9150639008433912496192) (lf 14563844233) (lf 14563844233)) (node (lf 954875284410613892) (lf 7674737351848366751806) (lf 954875284410613892) (lf 954875284410613892)) (lf 13355992209000575549482) (lf 116557293060180)) (node (node (lf 15100813457) (lf 136354072559706) (lf 15100813457) (lf 15100813457)) (lf 1062963875027648652) (lf 2007221) (lf 963856088875843612))) (node (node (node (lf 13221601413) (lf 11543543852) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 1044942874816839688) (lf 130303739125925) (lf 130303739125925)) (lf 135804116066455) (lf 3260747)) (node (node (lf 14026940553) (lf 15436513382) (lf 14026940553) (lf 14026940553)) (node (lf 171531867439144) (lf 8191291199919214952470) (lf 171531867439144) (lf 171531867439144)) (lf 123709958062240) (lf 3383707)) (node (node (lf 18143888236557) (lf 8634112166567665778764) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294601) (lf 1044957172494745668) (lf 4765294601) (lf 4765294601)) (lf 1957999) (lf 15033491552)) (node (node (lf 1351717) (lf 136354877866086) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 1693419988264583256) (lf 954862088324022312))) (node (node (node (lf 11342585993) (lf 963875885453852736) (lf 11342585993) (lf 11342585993)) (node (lf 16174653585) (lf 7231790286609372577804) (lf 16174653585) (lf 16174653585)) (lf 8120901717) (lf 3490139)) (node (node (lf 1243008891726479364) (lf 9150539923744552026166) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12819292319) (lf 7231871364596804927524) (lf 12819292319) (lf 12819292319)) (lf 13134604253569890156580) (lf 11275395112)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 1044957172897398858) (lf 120410416455883) (lf 120410416455883)) (lf 16175194345) (lf 810742501396021276)) (node (node (lf 1368103) (lf 5682227753418909384712) (lf 1368103) (lf 1368103)) (lf 132505178579089) (lf 3514795) (lf 8265060171711282511912))) (node (node (node (lf 112710479126669) (lf 13691682892) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 7674737324360576057356) (lf 12148170899) (lf 12148170899)) (lf 12765696389844703002650) (lf 3359083)) (node (node (lf 10256632915856606773254) (lf 9150503900445091135552) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161633475) (lf 7969885243834116915238) (lf 14161633475) (lf 14161633475)) (lf 8781695141208057757862) (lf 1008906381149601846)) (node (node (lf 14966841503) (lf 8855446079352376918102) (lf 14966841503) (lf 14966841503)) (lf 42336231399437) (lf 2007267) (lf 1116991674104348700)) (node (node (lf 1384489) (lf 7969669054559328321544) (lf 1384489) (lf 1384489)) (lf 14430134467) (lf 3195163) (lf 918833291573428268))))) (node (node (node (node (node (lf 548883) (lf 98967590043692) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 7453178234893030866952) (lf 11342766245) (lf 11342766245)) (lf 46734814781461) (lf 3244321)) (node (node (lf 6346382602072256233604) (lf 1053958873117704276) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466515) (lf 1044925283435839508) (lf 1466515) (lf 1466515)) (lf 122060489244826) (lf 3285391)) (node (node (lf 14429905047) (lf 8634031095177303195712) (lf 14429905047) (lf 14429905047)) (node (lf 5704884293) (lf 8191291208715307974694) (lf 5704884293) (lf 5704884293)) (lf 132506789404841) (lf 954868683179196480)) (node (node (lf 10805829789) (lf 8634112172065223917654) (lf 10805829789) (lf 10805829789)) (lf 114912724082885) (lf 2023603) (lf 7527136358968959959068))) (node (node (node (lf 872488965) (lf 7896161321232462676012) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 7969759126551875895304) (lf 33538124898341) (lf 33538124898341)) (lf 52232641372183) (lf 3408193)) (node (node (lf 1187857) (lf 1035951071677956192) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 1044939577221431318) (lf 135802505322647) (lf 135802505322647)) (lf 1008928926708908190) (lf 3473785)) (node (node (lf 118757994446984) (lf 8486457149184428113996) (lf 118757994446984) (lf 118757994446984)) (node (lf 118211393151171) (lf 8191327250706466537534) (lf 118211393151171) (lf 118211393151171)) (lf 1071986469458690218) (lf 1008923973335646294)) (node (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 7986798679) (lf 1053928081826021404))) (node (node (node (lf 73735) (lf 918834391621926966) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 8781541966586139164680) (lf 3154468903) (lf 3154468903)) (lf 9076798002144061472918) (lf 3391829)) (node (node (lf 1812111379) (lf 16644472952) (lf 1812111379) (lf 1812111379)) (node (lf 12752142490) (lf 1044942876024799258) (lf 12752142490) (lf 12752142490)) (lf 6913040483) (lf 1035913685262712860)) (node (node (lf 10478020867438799962124) (lf 136353133035596) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5436383241) (lf 7969930297422576746566) (lf 5436383241) (lf 5436383241)) (lf 131407411994831) (lf 1053968765702455398)) (node (node (lf 99517413499043) (lf 134705744773128) (lf 99517413499043) (lf 99517413499043)) (lf 8781650092566125297862) (lf 136905574121688) (lf 1035926881616838696))) (node (node (node (lf 614411) (lf 1080969475765698624) (lf 614411) (lf 614411)) (node (lf 105564660367504) (lf 7305631306099873546252) (lf 105564660367504) (lf 105564660367504)) (lf 136904298930391) (lf 3440993)) (node (node (lf 10537312389) (lf 8855401025763917086774) (lf 10537312389) (lf 10537312389)) (node (lf 12953575585) (lf 1044928583178731558) (lf 12953575585) (lf 12953575585)) (lf 13208400238163494748198) (lf 100067638829110)) (node (node (lf 4228112407) (lf 126458065109076) (lf 4228112407) (lf 4228112407)) (node (lf 120410416439491) (lf 1071984268622544976) (lf 120410416439491) (lf 120410416439491)) (lf 16175145169) (lf 9150359765465805717532)) (node (node (lf 88859811120682653817520134) (lf 7674476113383164837896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1080987069898670224) (lf 3244301) (lf 8634031081983163662376)))) (node (node (node (node (lf 1204357) (lf 1116991675178090540) (lf 1204357) (lf 1204357)) (node (lf 11342749833) (lf 7231844327605877866504) (lf 11342749833) (lf 11342749833)) (lf 12544308434414017740820) (lf 3227943)) (node (node (lf 7527046286980775231620) (lf 981902378591273046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098977826827436180) (lf 7674737328758622568468) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332690034775) (lf 3457393)) (node (node (lf 10134659209) (lf 117660629778496) (lf 10134659209) (lf 10134659209)) (node (lf 55531042021381) (lf 1071984265803972646) (lf 55531042021381) (lf 55531042021381)) (lf 1117024664621465768) (lf 1035933476472012864)) (node (node (lf 10805813393) (lf 128657222615126) (lf 10805813393) (lf 10805813393)) (lf 130306155323589) (lf 1108019663920054450) (lf 9150449837458353291292))) (node (node (node (lf 2483200005) (lf 116559775957036) (lf 2483200005) (lf 2483200005)) (node (lf 1351112876580225060) (lf 7969849198544423469064) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 119311441748167) (lf 3162439)) (node (node (lf 2214731785) (lf 15033860192) (lf 2214731785) (lf 2214731785)) (node (lf 1107986125593821334) (lf 7969876227838769135638) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332689952801) (lf 3375485)) (node (node (lf 10671595675) (lf 116561923440716) (lf 10671595675) (lf 10671595675)) (node (lf 963883583311200390) (lf 1044943978355015748) (lf 963883583311200390) (lf 963883583311200390)) (lf 16175177963) (lf 14362402902)) (node (node (lf 15235063971) (lf 131956428636256) (lf 15235063971) (lf 15235063971)) (lf 6375989319) (lf 16712130775) (lf 131951865233436))) (node (node (node (lf 1122439) (lf 1035927981933772854) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 7969930263337716285448) (lf 7449468967) (lf 7449468967)) (lf 5973401685) (lf 3359063)) (node (node (lf 12013707411) (lf 8486421108292781178934) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 1044925284241145888) (lf 4362575901) (lf 4362575901)) (lf 15504007363) (lf 954855489039663144)) (node (node (lf 88521223348365) (lf 9150548947436481200212) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477229060987322376) (lf 1044953874094030918) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 131957436235982) (lf 15704612970)) (node (node (lf 99517413499013) (lf 1103489671851704356) (lf 99517413499013) (lf 99517413499013)) (lf 62128917192781) (lf 958525) (lf 12080971816))) (node (node (node (lf 1663115) (lf 963882482523619404) (lf 1663115) (lf 1663115)) (node (lf 131954281611408) (lf 1044926382410612748) (lf 131954281611408) (lf 131954281611408)) (lf 15101272277) (lf 3391845)) (node (node (lf 14295408773) (lf 123157516910646) (lf 14295408773) (lf 14295408773)) (node (lf 13356277955) (lf 1044939578295173158) (lf 13356277955) (lf 13356277955)) (lf 128108608413863) (lf 126455917895782)) (node (node (lf 12819112095) (lf 131955623329876) (lf 12819112095) (lf 12819112095)) (lf 8634004080183119200394) (lf 974947) (lf 954862087518715932)) (node (node (lf 127005875314855) (lf 7674512142180183867400) (lf 127005875314855) (lf 127005875314855)) (lf 6107603027) (lf 3260687) (lf 8855446054063609479208)))) (node (node (node (node (lf 1597575) (lf 100067101294636) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 7305649318299359805448) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1098997070630109380) (lf 3457325)) (node (node (lf 1302673) (lf 1080981570393604182) (lf 1302673) (lf 1302673)) (node (lf 4228309031) (lf 1044925283570057238) (lf 4228309031) (lf 4228309031)) (lf 123710025195679) (lf 3391859)) (node (node (lf 14563860617) (lf 1116998268758032448) (lf 14563860617) (lf 14563860617)) (node (lf 954875284410613892) (lf 1044957170749915178) (lf 954875284410613892) (lf 954875284410613892)) (lf 136355549880488) (lf 1080976069815566412)) (node (node (lf 123705863938193) (lf 9150639022727563657306) (lf 123705863938193) (lf 123705863938193)) (lf 936861435992506508) (lf 958549) (lf 9150539909450900865052))) (node (node (node (lf 13221568645) (lf 119858310889516) (lf 13221568645) (lf 13221568645)) (node (lf 11611234469) (lf 7674728314962298044424) (lf 11611234469) (lf 11611234469)) (lf 135804250415303) (lf 3490121)) (node (node (lf 1187981) (lf 1474660) (lf 1187981) (lf 1187981)) (node (lf 8120623145) (lf 7969885235038023893014) (lf 8120623145) (lf 8120623145)) (lf 123710025179345) (lf 3473789)) (node (node (lf 14698111123) (lf 9150593979034708475980) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1044949475913236548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177901) (lf 1035951068658057312)) (node (node (lf 12013887651) (lf 15704342628) (lf 12013887651) (lf 12013887651)) (lf 14966989007) (lf 16577650871) (lf 819754099502661672))) (node (node (node (lf 1122313) (lf 12215287862) (lf 1122313) (lf 1122313)) (node (lf 16174653609) (lf 1044953869933281288) (lf 16174653609) (lf 16174653609)) (lf 8120901719) (lf 3391835)) (node (node (lf 14161207443) (lf 8486457137089800208438) (lf 14161207443) (lf 14161207443)) (node (lf 12953575607) (lf 1044949473497317408) (lf 12953575607) (lf 12953575607)) (lf 1053968771877191842) (lf 1035920282332479528)) (node (node (lf 86321998758028) (lf 8634085149367948017748) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 8191291228506517274698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 202317723713616) (lf 810740302372732956)) (node (node (lf 810740302977712260) (lf 134705745428568) (lf 810740302977712260) (lf 810740302977712260)) (lf 132506252353743) (lf 3260675) (lf 105564391079976))) (node (node (node (lf 81000834017446539126980612) (lf 1053954475071193164) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 1044928581433901068) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3539301)) (node (node (lf 117110136283269) (lf 128655075131446) (lf 117110136283269) (lf 117110136283269)) (node (lf 13624729795) (lf 8191237165519779430438) (lf 13624729795) (lf 13624729795)) (lf 135805189808295) (lf 1474699)) (node (node (lf 14966579355) (lf 9150566962934502342742) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 811091) (lf 1035926880811532316)) (node (node (lf 8486322021408760414342) (lf 7231799291609604079624) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14295916739) (lf 3227927) (lf 131952670539816)))) (node (node (node (node (lf 1335443) (lf 8855301941074556616748) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 7674593206973476683784) (lf 15772000427) (lf 15772000427)) (lf 1761367) (lf 3227961)) (node (node (lf 1302663) (lf 1053962171652587610) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 1044926383081701398) (lf 105015642841255) (lf 105015642841255)) (lf 122610245099679) (lf 3375481)) (node (node (lf 14563942537) (lf 128655746220096) (lf 14563942537) (lf 14563942537)) (node (lf 116561924366468) (lf 7969885257028256448574) (lf 116561924366468) (lf 116561924366468)) (lf 13355992207350703931434) (lf 1035944471588290644)) (node (node (lf 15101075617) (lf 1053965465221365856) (lf 15101075617) (lf 15101075617)) (lf 1695823) (lf 2023543) (lf 8634040082585348653084))) (node (node (node (lf 11074183301) (lf 9150638997438796218412) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 7674737322161552801800) (lf 11611185293) (lf 11611185293)) (lf 9076798002144061571270) (lf 3440973)) (node (node (lf 1319057) (lf 1117021362528911466) (lf 1319057) (lf 1319057)) (node (lf 1405189058732671016) (lf 1044949472826228758) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 123709957996704) (lf 819740903148535836)) (node (node (lf 33537051025429) (lf 126457528238156) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973352519) (lf 1071984267817238596) (lf 5973352519) (lf 5973352519)) (lf 62129856929895) (lf 126452897726564)) (node (node (lf 55528357437477) (lf 131957099724906) (lf 55528357437477) (lf 55528357437477)) (lf 16040714443) (lf 136905775456473) (lf 963869287578779688))) (node (node (node (lf 756683911430455428) (lf 981890283963367488) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953395345) (lf 7231799293808627335180) (lf 12953395345) (lf 12953395345)) (lf 8120967257) (lf 3277151)) (node (node (lf 10537312403) (lf 116560447045686) (lf 10537312403) (lf 10537312403)) (node (lf 105565935550622) (lf 1044926384021225508) (lf 105565935550622) (lf 105565935550622)) (lf 1603345245796859940) (lf 98967590330412)) (node (node (lf 2214846487) (lf 1117009263874310228) (lf 2214846487) (lf 2214846487)) (node (lf 129206509478091) (lf 8191327260602071187536) (lf 129206509478091) (lf 129206509478091)) (lf 16175194321) (lf 7527046286976412385308)) (node (node (lf 30239724216359) (lf 6124949611188743929864) (lf 30239724216359) (lf 30239724216359)) (lf 132506252353681) (lf 3178761) (lf 918826689671823400))) (node (node (node (lf 95118293049477) (lf 963886880570130516) (lf 95118293049477) (lf 95118293049477)) (node (lf 1499315) (lf 1044943974596919308) (lf 1499315) (lf 1499315)) (lf 12765696388194831515674) (lf 3391851)) (node (node (lf 10256777031044682629126) (lf 112163071557696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235375299) (lf 8191246172719034187814) (lf 15235375299) (lf 15235375299)) (lf 9076843046387410583718) (lf 100064618643510)) (node (node (lf 1318945) (lf 9150593984532266614870) (lf 1318945) (lf 1318945)) (lf 44535388872717) (lf 2007251) (lf 12080873500)) (node (node (lf 2751782949) (lf 8191029983444245594120) (lf 2751782949) (lf 2751782949)) (lf 14430134419) (lf 3490077) (lf 954862088592457772))))))
set_option maxRecDepth 524288 in
private def p20972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c18c45f38b32174a004c5f30011105620a831a8d4b2e640ec469d8c561742308c6110c420aea34cc01f01aa0a340ec439181720e4404542f385de0c6a158c2f505e6163a154c2a90b0e0ac2223c0ed088d19fe1d5867e8d2301ac5d0468780aa1aca03bc06100ed1a0e1a58ba480b3011c02c451f8b92147a28ec5c90a3911ee2e5847a89bb165426e41e580960792096c063025901d6030807486b3019c1ac4325809a0c920f3c04b03cd07a602581e881ff012407f4101809204021abc06706ad10362cb840c8823165c208440f8b2e103a205c59708150d6e033835a88ff172c23f447d8b9611f2204c597081119c63c68764845f0b3411744df8b2a137a26cc59509b1136e2ca84da8cd71a9434c46518d4a1942316c6a50ce1175634e85d48c3f1a7430f462b8c5a18aa30cc62d0c31180631686008cd319ac334465d8cd61972326c66b0c99190e33586428c6f19ac31b45ff8cd617fa33ec6910d0519ee348867a8c831a4432046358d2218d2339c6910ce5175e35e85d68cf31af433e46618d7a19e2311c6610c45197e343865e8c431a1c31046098d5a18222e8c6bb0ba11a6e35c85d08d2b1adc2e845798d3615e22ebc6950af100262eb80088bab17540044beb815e011c5f54639809618e2317c0c9009218ba5f1c5cb17c5118e2d78462972716645c94b8780aa2e1a5c5c0bd171512e606084b8811f01a4047408b80d2022a147c59d051d07ce02981f286df01bc1b7437380de0dca0fdc05303f507de02981f683eb014c0fa41f980a607e2111c06d044510662cd841886630154198410b80a2042a044c0690111021e0348086811b01a4046441d8b36107220bc59b082d106e2cd841a851b167414642918b3a0a422e0c5990b8117162cc85c481b301ac06c413980d604e2199c05506650cd602a8334865f01541974ba38b3a2e8a5cbc2f7172d2fae5f58058980b134c0124c038a62174a30bc6910c2d0cde02a83369803129c2548bff87f6122a5fec0c107c9000e14d800297f701ac0bb869697f30084007831a80bf013c02f420f806a083a18ec02306392fb60d481d48d67030c1da80a48d2f030c318c3b7014917f610a85670a2117ce34385f28bd717f431840918122184c2f54639848e2fb2312c6310c271ab431c460f80da02921b8c06f06e117ee23484c286eb01bc1ba45f1853a000a2f2c09904dd01de013807684bb097405242d58c1e1a7431282d4800b1acc34b85788007011c07e86610c26079400280030be103f602385e50bf603f2301c0910c0606125f5cbeb0305179e04b82668bc317842f34be387e2123c23e46ab809e00cc5f1423f80d202dc11f86aa97ef06440a94bf5833e130a5f9c10d05d117762ee864c8caf1acc32b46a38d4a1a8a323c6b30c8d2fc60c88158829f02d40a74bef877202925f5c6070bc31a742f04b838af217445c1869497372e6c26d46b58d6a1742355c03b010d19fe1768427064917e601380a90bd103f602c800101f917be06485ee8bef01bc1d980a48bdb17b404845ef8bde02422f6c5f70d3a17b22f7c5ef0bf203f20a7c069029e2faa2fac6ab0be917a602c80910bd2177a317c16301f9182e355860a8bfb1ab42fe46058d5618ba301c5e90c0517c607e80590bea1aac2ef41c18306037430286ad0be100be01781c083b71acc33f41d383a600440ed4bed834e07922f4c6ab0bd12fae01c808697d3014c0d481f297cf013c5f14be580a606a40fa468f8aaa176e2ed868e97c702ec02f4be1817609aa5efc5b7020e0a0415645c388be0f4433344638b36118c2e141b5836606d42c74bdd88e22efa2eec5dd0d512f6e2cd85d297b3041c1574bd78b4216f25eac5bd0b2617643504bd381d22f3e2ce8bce8d5f1abc2e84bd18b4e0c8c2144bcf84ee0a325e6c5b1177d1ac625986650bb3176435885d097972e640124bc981d22f1e2cc827905192f162cd83f308ca03ac20c4bc38b3609e4078828c978316bc2358bbf8b32170a34cc6990af119263528648977b166428285ad0b812eee32286558d7a19525dcc5790cb21a9434c4bb788522ed6322864f8d7a193a5d9c2c705920a141114bb184ca02920cbc07d032e05520cac19500fa05522bec57d0ba52ebe29883650729199e2de84b107d31a8c352866687c30f8404c83e8975b165c22783ed081106b60d681ab05952eae1658ba980da06ac111436d85ee0db25d3c06f07760bdc1ba428b8b3a0a2a5d2c33f148917e634385f8974709e41454ba180da0b2a5cfc09d014200925cec59509be2e6e2e886710d4a1ad25ccc1ad035e163a5cbc05507760cba5cac3c501492e4e2d685c48b8f16642e344b989722e461db83e6841f013c05d820f00bd2e3e05f826c888f03840e3802486db01bc1dd836c8883111c2c28440971b110c22085b317192e2603782f117112e361da84a580aa0bbc19844a1894a028c2504b8b876a0f9a5c4c38707660db25c3c3b5065d2e162bf85d297071af43574b818d4219be359866e96ff172c1178b7d8ba2185c34886b696f714e42e94b798b1a16140f782ae96ef16342c2817302ea0ab25bac5cb06aa11fa40fc5850afe11cc2e140d981b204e23c6c2cf05a2207a3b2c78d059a1d925b9c3f707f200925b8c5cb091e0fc423d4b6f88a60f2c5b745bd8b2616f249bc3cd07a224da5b7c3230699) (ReplayFast.packedGroup 6 0x142428286d895ef0f443814ab9802e002c18d4ab180aa013c5a98a5586822962377c5af0b81198e331852300aa013c3778a5506822d3236cc3d10db1288e1f684088cc7148c3778bbf00a2015422085b114460d2c3314a238df60cfc55c49ff8b62342a366c0a1013e16bc254466380aa01440278a5513fe109452145238cc601540298051009e1bbc220852314aa27fc5118a43053610945e686fa8a47198c5df86630dde014402a8441014202542d685b10b8e2bdc366850b07ce2ac429187008d9b1b4436686d706462ae257bc0a1012a014c1018c0f160d1bbe050809f18ba12a21f1c5d3014202541f3853507c5198e23586ef0cc6028404f805309522ac457b8567160d2bde33186ef013e02842548ab10a16159c02a804f14a22d241018d0695631384050809500aa014c1f3854f160e2d242718b648ddf198c2df80a1013e025402a804f002e002c238846b09522ac437783e714a22d2418d833d16691bbe28287011a161bba558c0a1012a014c02880170016148c1f385050e3e1cfc18d830b15ee0a6c558452380a60144291466388d611c42258d1319a62bfc331870095ff027c050846b09522ae42e085ad0e960c8c3974ab980aa014c0288ab905362bfa689c5b10b81344611b82669a1f2ed42044d0d84b60752685c05300a209dc1574d0986462c02331c6fd0df6198c37c4d0786461b42682c30b15e130f66748c3c8cc70fb45e884b10c9e198a55ec05500a6013c00b800b15f6287c19e831b15e5148e583829b15791486290852309f1340e2c4858d037534065cf833088f306d40f9412d88f204b20a6c0b5029a021a67fc3fd05fe163a67ec09501260bc4020802499f70d746114cf98b3a2dea67bc6a10cde136267ac5b70b1d33ce1fb831899e30c2c677c4c909b133b618484d899d705bc3074ce988b2339e1858c56880f15dc20384dc99cb1a2c2ac4cdd85a23372671c15502a600e40454ce1898e13641c08cdf8c8619d266ec0730d2a19041c24cdb88de316a5d2c06f00da2e9266cc66f0d161552346c62d0d19335e034806b03220542668c58d051533260378069003a00346684add813a01bc03685830b5a332254ac1bf152a0a6c56e4cd5837e137a531ccd514c60de452f4cd586f60df455646bb82ba1aea669c5ad0b812bb6552829b15d9334618d8396999f11cc5df446788ce3172666c19f05d115e61868579199719342044caf80d201ac6574cc98a5614b4297854e998f1a842de4cc38a6a330a660c06900d63302662c4611895330e037806907b20e62660c19902a932f6037806b197932fe5da840a997b0fd42454cbb804e0162347c68f0d2932e634a867309b132de0df8c7c8aaf1a542ed8556996b132426d4cb3841e0a42658c3e707312ffe037806b17fd32be0c88154995b06441744cab80d201ac0c98154995301a40358154994f17742054c37986e1ad2652cc5f0811328e2c985bd0d4219bc2ec857309b532861038bec993f06a410381f4993b00f404547e58fca0c243ec4c9b8ade15dc21444a5820e0fcc20b8443088a0f042524c99836e06e42c746258b1e06e416543a996e2115424786570cca12ca176c3a905da0c94312835a992f03b41484c95816e08e40454c9387860cd2648c52f0a49323e1fd8c38991b132426e42d58c1e029403582ca80eb178403a429d8a62149a124c043004907a626785b50b1d069e12481a7053a0b540f44c8b81321532644c17301a6042a218c431190f0f0419a4c69877631a22f6c15f0bda0402642c2d704fe0b12641c08502b1320623985c698cf067c63346978d2e130a63fc64b0ce631f254dc299153531f626384da98f70fb4226840a98f319843364c7788e612f263ac0e9051931ce078828c98e312541b74c6f87ea105a636c46d18b531ae29785d298d30bdc1984c67898612f434b82e898cb16145df4c638c5a1a0218fc04106310c5618a8013063d318634a85db0ab102e605c808a98bf193434d4c5d8b5e2efa62dc3f50831316613c82ca98af191c33784d90aee102262ac6470811314e1fa841a98a309e41464c4f8b6e1122119cb7d0465313634a867d0a3d312e1f98418989309dc14746158cf21852623c5b7020e0ab2622c59d0ba5310e22584ba988306641744c3f86ca121261ec665096130ee2db810708ca110a61cc133090d30de324840a986b18042e84c3383923052079c0f3083530c622d840b0812036c1818159073a05fc1e484b4985f03ac20c4c2d843e149a615c2790589051e0c081469853132428f4c2787de11fa318c171018218c2612c4cd0a49152e2af83b90a95308e24e83fb0909305e29c839a8903120406c4c05817600dc60b4b4387f6124c2424435821610d40944415808210525a0c4d518090e8e1d183a5075e2d021d1cb5707462d0a610c4f109ea163a60fc2fb05f2163a31cc2030c713076158831698370ed41984c1987e6105a60bc21500bd305613b828a982701440bc80a4982314c429545658aca174a607c56707cd303612185d298170b7c13f82ca981314dc1224c07817600c402f4beb85b2029234bc17d0d2d2e560be8b94974b13342954ba18a8602923c6c5350ba51d96065810a806b00d402f46bd85620c6a35dc027027a2faa35cc3c50a9d1ade297852a8c23184431c462f853618ba2b0c5610ba51ace17783168d5b)) (q (ReplayFast.packedGroup 6 0x1dc40a3885e989f350462782cb0b02174a627c5f31a8235f412d8ba702720a1c16282df189e0d4c1d4c8af075221aa6bec06f1a820d74683813504b635f26bfc5c909922e6a6bec5d30b0215ec162825d00a2014c6964d7b87660f9a6bcc5ad0a0535de2d985029aeb0ecc25d48e98b4616944744d73891e1ac26b8c0a305bd0fa625983e90b7935be1788d6e81e70c4c0794d6f88e2105a6b6c5930b2a22d26b5c2b90f7935a600981d69ab7005c6ad4d6787fa00926b2c12b184d358e33c86889ac3216c15a88489abf061c0524d5d831e05526adc0a106e930c635086a90c8e19a46184d598c9a19d23bbc777059e218a6a6cd4d0ee105ce0b980d30271030606083e69a830d4c10c8d409aaf0efc2a64d419a8223026aaccff06e9354e2638cb897772eec2074d518d16154a6a7c4590815350645b8d4111193536167885e9a970b7415644f98b5a13e269ac5971a69352622c844f1121351e1ff858e9a8b0fbc6138bbb0811318e2648c6309b10ea6451877f11360ea44634c4f87fe04246274d4380860c6a691c21906a6348c4608219116e3506264851f0d0234fe3168cf0875306041d44d239a4a348a545ca8b024d34f612c80a48d3b1a741724c6398c6147a69dc53f12cd34e619184e49a6f16f42d1889a9a6b346445b4d3386162eb2698c32f0a0534be2258bbe970b2e142434d2d855e0b7a3bdc77b059e219a695c77f059e21aa694c5930b2e222a2f6c0490bd931362e48c4c9a4f15b42ec4d258ede0b3c42d4d239106221c690c5951a31347e1e88558828b06040a24d1d88a6253268dc16b034134662e484c9189934162d2885699c3116c22688988e1b0ad442b46fd8b92230221ac17b08691a660658698885b168c21640038406000a0d3c30919c1059e0b381a6894b119425246e187921c320b2c6e10df904b60b2812c98ef064c63b467f809a19fa387ccc50e1d01de0548076890305dc2404cd99a0a336268bc37106de0bf461c4d1582661222687c1331a0f121c2c682ca9a0b0264111802306dd33660458cd58022088a046c0b7011932fe23784ba9937067c25e4c0f86120e0a5dac199097d2ebe099874696fb2df41184b6584fe0aaa5a4c46d177d2cd62848cd2960f06a40fb4aff8b1613fa57bc58d055d2b8613c82c69563081c5f44a8b8eca04a20f2c1a503fe0792216c3ed085a114465f4a51861a3232216c45107da10b250bc2d1101d284e2d385a31379284606180bf09811c361a0870c8db302ec13746cd859608dc5d546838d9a294c3418a568d9b1b643664a0f94f628f403ac02700e927b666c84de8eaf08dc3a4c1ab03a91d1e1fa84868e7f1344012473985de2e1a0d8c1b1044501d6054807500b11cde05780588e6b14c426983630a491cae3ab875d037e1dd2393c2670a6e09ba390c1b503e91c6e390871b08aa1c62390c45b08a21c9a383c0510e0e0cf41a08aac8e3f0ce4528471787de1022388c3ef18a91c3e02880550882028404f8c5b094d03fe0b4842701fd1c365978347169509360b3824c8e17283c509833914211c265228a3d0672294a383c051009e27dc381c33913f517762ee85bc8e0316342c384488dfb2cbc1a48b4e8dc30cf41a18b3a8db30d0c1a08b60894b16dc25246d7948a0cec51e46d58a6e174a369c15f03090df6524837d13cd1b365a5834b169d198e2eb869e8be30d4431b86a88a03158c28b424d849a17c227ec5010b0613f2291c539010a0e72251c0a1002e0afe29a852f06dd00a615f86630896148c01485090a161b34251847108d61b4c1e8871b0e4e1cd420687368da7005c005831b00aa014c02887210e821d24396830b06462aa414d8af089472bdc37e40298cc611c42518663005211ac23882bf0a460154029804f002e002c36686fd0df21bec1e887030a0a1c0437f831b06460c2c57f8a328d9b198c15f85bf00a6014413f82ae8053198c23882bf0052198c291805500a6005c00584a305661c2c38383d108d61c4438485050e1e0c6c386832303c23412251c2bf0cc6112c29186d30d9e11ac36c86d50da21b5c206c30b07da343c5e840298cc611c401442bf857e148a014c52300520afe2e086cd156100a601480db0a46198c4f6840d0896166423582bf0a0a1b6439087410e5a0f2c18583ed0e2e102c325867319aa2dec37142bf8cc611ac01480db13da103422584a30e7e1ca415f871c894700a4331846b01b6148c4f6840d002e002c18d8055009e0054251871f0e321c84191850b04b61b3c0ea86e1037e2b841a38a168947148c1e5866308960c2c208864b0c8a19cc32784a30e2b131c26c44a38e561c54331844b07da2f4418585230792028404f804f09b233c464d874706822ebc2518a3a881b198c225871b0e6a1ce4235830b0a0a1c9c39b83ed17a22ed420649ed8a46198c01480db08960f4438d873508d60c2c39383ed081a192c32286730c9e136464d8341151500a60148523002e002c18d89ea857f0fb45e88bb518f500a6170852313da00a4291805500a60d041a38ab915e100a601480b10b76015402880170016080c02c85e30c420afc14d831b06820d1c5544aff84062bc24f6c66308d627b4545c0a1013e013c00b800b09520c6c51d49ed8a46028404f8055009e0ce42548a4293d701544f58341068e2a2a4f5c055009e27b419c89ea8db3) (q (ReplayFast.packedGroup 6 0x166c1a983f5175e121c09585d30a6e14d40a48d6d0efa21ec4078a170bfd05260448baf0efe02241fa84870b36174c29a8537025617241a981490a6a14dc408860185a221f426485930b92360c35a41498b26201c438887305a21a542e886410c02052218fc3f5063d273e2378c668c8718b41848c8c863f105c62d82f1063d17fe34d80730bfe190c0a448a5876632fa0a4c38302920c0c06d841a90e321cc03988068ed70fd4021803f08351d766b685c906a634ac463886b0efe22dc4578d210ba208646c7887089f3166413f85b10b1d0226044888c87530fb417fc30b06cd08b6665867484570fbc1f68976828f22943ae82cd0ed5022611580890a6e14d41b883730046088c1d98147097e028c0cf802103260ea20a3c22b011208b429a837305fe0dc41df8ba709f20d4c0a3422d918208ac04485370a6a0d4c463887d116e22bc40888a3061a116c6c983ef081208b43258c290ce6089c52848a986161dc2044c08911810f661868770834f11641858408811317cc0444147915e22dc43e81a71179050618589ce81130504044814707b212fc0c9877e828f051c0a0808904560d4c1b883b31152064c25f48a98b92318c3ae41478282022411583530efe22dc45185d30b02051c1ec8d410a4612ec1658303089604ac6a2414791460fbc1a9837110fa0ecc62181468d0b0fbc3b84141811208ac34288a9028129761868c5691670b5c0f788b28f8b1f1415b884c91531dfc45b88a3118e22bc1f7845b14ba21f42be85d30b0222a4607cd3f0cb122a622d88a31ab62e9c1a98c2716e204ac44d819505960b1c10c81b105b2183c61483bf0d0235dc35188a894bb0c341b3c3670c9610220a0c68504560d4c2e48597102222dc451886b118e0b34690870d0d5e086413f865502811dce166869a8d0b096c43588c704ae0dd615c87ce828f0c34204864b0ce6190433e8a51070630a40de807104320912044c089118104fe13f82cb06ea04e2044c13b011204fc0a388b719721b7a0a0cd65059504fe12d8cd48113172409d8597045622dc0448147114a341a044c13b06a60dc41b980990146008400982f1011203e409f8219075104fe09d8c291a421a146a682cf0cba309c42c813f02820c3452e43a982720ea4164422b845614dc29a8d0f0ee61ffc37e886d0ede0b4403988830b2a14d443683530d2a190460747ad843230a23b9c22b0a6a14dc1a98d0f1a5a1eb429a85370dfa1dca6c6cd8d0ce9365613f8c8505ae16c40d882aa9a5b08ac29b85351a1e34b46ca422d861a1a04342862d0c86294411683829a5b0d4c45b8d990efe17246964d998a6a21f2696c2d11a59365e16e860e9b2b08ac29b88109a1f06dc6874d938b9221f469688b69b231a9c33d84e49b17078456f422b845622326aec27f194b16d415744838906163a3b8c59719491b7e2e48d34845708ac36f87710ef11b7e1158d5d06a61b7c6784d5d8ee21dd236fc66d0cf230a410c8d0f0efd0b5616a825d80fa3572115c22b04ba1b7a6c4c5b7020e110a36fc6df118134a62d88d288dbf1bf445b835d1a6a0b4445285d30afe121c09a806f0dbe2ec2131c263014914162da85049afb06c45b24d358b2e341e69f86b491532f5c45e43678ce633ba115c22b111900ee01d808e845709744548d0f1a0e1d743bc876d0eea0d9c1a9822b0ef1318e3b687751a5a08ae3b68775061a132463184d904563622696c30d0b2e1a6c35a8d190c8618b41c1822914a1341e12e8d070b2e0d4c37e887710160b44039869b0c860c1c1c14d298a161702683c25d19a9141628285c099b3030c1334cd5916e21f41b38cb985a22042452c2d1059e1fea1b3c30d099217242cb8cb8836f229466a8cd9036201bc68b813302aa028c1b38b9f090e055c5d981b70b0a04340c88d2c915322a410c835310da221c44184c91852360c3404c4f8c5a2942454c77111521eb41a982190ba615fc243813318c522a612e821906a622a2605c27f05ae0b1a459c5b516c922a637e88a90ee7202c1688772915322a41688d349153201c62787fc846701cc11947738b2e1dca452c01f04451dce40588b310ee0c34039869b0c860e0a12ec5f304ba221c6be877104ba096c69285c91a5221b434a867311061a762648cec84bb23043b8877f04b621ac60582cf0ee6174c6838581026a0b14169806f0de61a740bf84bf076609723b9c25b0ee521c63158181059e364c1624773981635f43b883531b2222a43b98861059e17242cb88a51b1621c26c8cd911181364e16982e49b171a6c34a830d0c8619cc1c18d8b1919364660587710efe21ac0c082cf0ba6160416282d30d3b17242cb869c9b1f09fc3864d8d8c9a10426c5c1bd00e209126c4ccdf0705361e15b87b89b0b0ae43dd4c0b84b6302a6c1c62d19d9069e1e581a689f3141427c4d819b0211644bd4d81889a26aa62fcc5f0821348e1868a2298c71db43ba8c4f861a318a605c7711a452e1613f81e88ee304cc5c245918f9a0acc42a43a98272302a0a3cd4104b6051c1ec84bf0ba605fc2c88581058a0b4c69586fd0d3a21aa0a3c14711190dd613f82dd0589051e6be8c4f01460dd417e85f31a82096c5d38353028e05d40bc82cb0b0e11241d441478dfa028c1ba82f104b60d4c16282c90b0204ac2b2839d00e222bc69585970ba21a6c300865d184e) (ReplayFast.packedGroup 6 0x164c2e4842b1b321ad468c864906a6122c68a83eb091a1ac231dc13317562e8c44641958266008c16382d9191e0fec24e848b12fe06541b746379b9a022446346258b6e2f622eac30d1b1a29422e7c3fd03d114766ac8716890f373c33a4361861a0d846138410844f165434785550d1619bc0ed8cb5044e14721b0c5950b92313a1abc6630b790c7e2de8b8119690a1e18f847c84eb02040ac41a382660d841434157975a26ba044c089179222ba044cbc116fa165404481571b2a2f2437e889b10ae068c45186af0d6a19543248be30322189409581528347226c2d588c109921bd437886fd0b2a11dc0998db507d616341fa82cb1996223410c81a3089a1dc469086af17060c34182830f0cf209d428e85d5075a18ec1ab40899782022212ec4591879052631b867481132df412e8bc901122304264889b102221f41aa8b710cb2196c316867d0a3e089c6468a5106060524446408981122f246ce848706e6231444d888d089a30f214ac5cf0b9a226c42b83f117c616ac14a8bb884bb0974044c1570b3204cc6da8dc70ba616242c68dad05960b1c66582d9002a319429d81b7011230040c8809919c5319616c81b1043204cc6e3819506e6183c1ae8d15172a0f046bc88c5118222f429f85551ac61472613c0db037a0a3a5d9c03f17d909765e488a282af2df40ab825d17662f244088bc51792165469f82cd0d2a19cc613888c8aaf0d4c16685950ba2186411a8071045e1a543398c8d0a360c0c6e28556984f33c44604bb3979221aa0abcb7d1792055c095825d10d620445e482cd0b2a34fc357865511462f8c44d415782ae2df65e488b682af16545e4825d02ad1a0607584710831055e69f8d99118221ac408889b0ee6176432686270c4a055c0a9807102fe2df461382e48c4b036c0758c7b11191476264851c84bb1664099825d0d0216bc5ff8c8f07f6127c312827f0c011a060998db50b0a163466582cb002206c405a81b71b6e12a41c1809901160abc086815484bb04cc2cc825d0b5e2ffc64783fb091a122c01483610c4a0a1e5d982868c4b1894665425d826637542c2858d059606c412e8db70706319415781150222054a12ec1331baa163466583f51792097416382cb043200541f5848906ba33ac0a988c1116e04cc24480db06a630a434086491a9e22320dbc133036e12226dac1331872122c6db8db49ba7186433b4bb381ce02040ab4b7d859a2df20c3c1331b5a0e0c0c38bb31ba53756099848b18720d746db84a89ba712241c6c38d02a91a161858684987b0f4461e4dc587920e5a6a8c3d119d235426a2c30b07de0d9a215c1331b890c7e18f842a989f313c35a47ad86aa0c3438b8d450c9604ac33e87ad059536ae22c82fe99330c346d5440599960b2c00f8023080a32626bfc5951afd37466ac84de894f110c22283c1094d18c605c863102a91dce2e487729a5b165c34d864d17aa15c469646938d2612c26e7c64d1a59373613c8c748aaf0b342ab4dcb87fa163a6e4c6491a5b34b42054dc784f237165d58ba29a5b036c14646938cd21a4a358c40b1a5a1ac20b7c383012e05bc671438385be0b1a114c22907051a263308688975b14fc4d342738b92270206ec5a30bba2eb2004c40b04ea09cc00480dc816b054c0ab80b50115370e008831c9b8315c43b84d3f8b9234fa6c3c869059a203a3dbc7b7056a361a3dbc7b7057221126dfc5a50b42235a6dec45f12b936ee68285bc971b04345c64db988be11744404db781362eca044c089176602246dac3bd095132c6034806f012602746584dab87da1dc24a4c94908b2117c6d54db3850e0b124bfc015014925264a4845d12fd25264a4845712b536c619784fc9b5f014402781249b5b01ac00d8cca92ff113c4bf4dab88a6253a6d4c5a50b4223d2243c0eb08e2121c20c4da788be114c44c4da58ffa0b3442c4da390060b3442f4da190020b3442e4d9f8b4a168c42540f581ea0a326cec8a31b37123c44d45918b2221a26ccc86b059a2042405c80b059a21923d9c7b9059a1eca6c9c16f02a5363e05b826a86eb0dd443542c9858e0b2403682869b0701ac03682c8850f0a1414380249afb01ac03481569aef172c2e489968bdf01242f74d6f81d62fc25b2c2d716c932b616b8cac9adb13fc27d8d6587860cba5d9c17d1765309e10c8c26914b09fc452414988e205226adc2d302fe0b926a6c2d7190a16dc6be4d418a12170269fc5cb13312e4e2848b929a5b036c0bf8152974f0c2c4db46858b961a1243bc27f0b6222923bcc68d0ab1194616b82e88bff046c17444878b0a2f72214c429063f194432c414981d61072044c089063e05221b9c5350be5052604483f5090e04ac5d781490b360d4c5d385d30a6e1de443b880b1ada1bf416885fe829334b40448149142e0dcc17e8d6e9a5b02240a4831f974e11c418f41498292231a452cd7d05891d762da84d10b1d180616f8bb2807300e41b8c0b7010d05260a48ba706e60bc417e808906e2318c12d88b7102218043bf437182922e9c1b88089114a05245d3837305e20bf40448c630eb9343e15c87be827f09fc09f80cd0595335643182cd1011201640282cd10c1332e11182ca8e1b1c344354c678b4226ca631c0eb0835316e22f84db18872e042de4c2785a60b225d3c089142f166c3c648718b160b120a4c5c90112)))) (q (q (ReplayFast.packedGroup 6 0x9c403881b710be0fbc26485c90b2a21142d2835686e701c41aa827904fe35821b0c865056a21421aacc7510d62234460830f90220b3436f42d58b6a13ea11ac5c912d508a6182828a837308a40aa41a38266122c2518cc11872125c24a8bb080e301c40d18279000a06e40ca8971117e351445042298ba60e4c25f41b984fe09e413881b8844f04cc1c6848a8373165444588bf113221542e484c907da16ac2eb866d19e106de13f858d000a04cc61c848b092e01bc30041a3800a161c66740b58a7e34e2038c0051b5a02d4038816f032a06dc0d1883f0e9a265c1f7822704520b540dc42298a76311445f4227832a35dc31d41a3836e02d4038816f034606dc03880b502de00140ca82271b5a1cc4114823505ab0f5c0d8812f176108d629d8c45114108a605a807102de06dc0dc8227800a06546bb82270f5a209420288fc844f165418789350d6a19241b088a0836f02d4038816f000a06544168969125a254c1aa81b707920c241c0863f0c5a089c64641b7925a25a40db819512a60d5426485c90b2a242416683090d2a31343398641045232320cac493191d01c605a816f1b9a22fc038819512e235144ce41b9800a06de0cc85fa80e30b544b88071107e2474202899680e30b544b880710a6a31144ce8d870d0901c64b8807105aa2672038c3ef00e105be2338004816b08d40b781b7016a27044ce81a38f5a251a05ac005046a05bc05a81990266068a0dbc23502de31d444541b1800a06640d1cccb059605540088c94816b09cc4b880b50362068c13989470f5a18ec41f41b1861e18da05ac13303720e0c00281331996004405a82cb0362008c00a8dad036e064c24a863109860dbc088848b0b0a0aba0dcc0050146125c68b8d1482df00142f9853b02de06640dc812f026631dc23984ab07ae130a0dcc005033236b41638ccb19c60b6400a8099176105be002816f025604cc0dc8bc9113e25ac1f78ba70e2e191432a847d091a31da0dcc16f02662f2445181b910fe1eb46d2868483730fc40b7812b05fe24bc3358b750c8619620b7c005058e332c165816f0372207c27c423586e608d21d4c12f1b6d08d64e08993075225c2118cdd30469089e0de828b111501c64218925059a09cc2ca89c300e226743b985d90c9a1974313840b01b6089c095847f0aae06f414788c680e3001409982cb043219e424b81891a2a05541a980711852185411841878266061c16382dd0cf10dce002848708ee0dcc0cc86b1025e1bd663b84730de312ac1e984c28d6300140cc85f302aa0e4c23984c28d5f19ec3294373890e0dcc4b5891f080a21021b9c373090d1016166868486e735141b9896f0b9610142d6882f0112259a202c4770b32101409585cb0b2a20bc48589510ee60fc432e847f0aae19ae0de828b1119121e1b9866b0cfa34fc4cc8955090e0ea44ba4487906e0224243468f813212aa243c979132a0fb459a87ed037e32d424388a28cfb04cc16382d90cf119ae335867d10ee0b7433c8d3f12261a3c4b9883307da0b34454468f906e16541668d068cfb17cc0c3867d18ea227a33ec5f3030e19ac489867d07da25e233ec67d1792200a33ec5950ee6193420580db051a228a335c5f30cd621dc16e89550cf336b400281331996065c00a80a506ba125468a466b830e255231dc969123a250416683d88c6f25dc64c8934844f0b1c6ad815283470fbc1f8894e811314fc113400987b60f4c0524005800a002413c88b68013001463a88b6800b00140048279115d0016004800504f22302002c089178a18dc00482790c76068c31b800904fe09e413884c90b9216544518857111a0fbc2d280050d4236ea0d1c00904fe09e442b80090c6e022433c8bff056e04cc0c8815301ce05542c6848b04f21bcc3e781a304be022a31dc45b1119022600482790b1a19e46da808904fe18dc26485c904e216544518d9f0cd6226a044c0090c6e09fc13c8271011218ec26485c91b3e165444d888d07da0d5a33cc637001209fc13c870c8cd70fc4335865917c604ac0758bf68ceb16241fb8d6c8cc716cc2c7865b899e1cfa24fc4d103da13fa215c75d00490d9e22b8890852b0c4420d4009801231d4457428780860c6407dc02303a9002607d8c750112196c00440fb98ea230421583670c6e31d4004819101d6054c0958bc508ee0a5416b8c85114a06c46ce889b0b3e0aa41f880fb050d0a566cd8d9f0992172c44d83f1050e0a545ea442b893e31d4044842b0cb72f146d3449f893e0d9c31b8c750b96226c6cc85a317a90d9e24f8c7500120d9c451463b88aa338443f449f978a002216ac13307f6323c665848b093e127400a802305aa0dba0cacdad02660654665436787ea36d2187c911059a20d2182c1c5039a0092004c637085618ec63a865b0012302c0958c8503620b5c22d88a307de35341548b651b3a226c07d859f050d00264608d3f08b6164c09d84c911461bc437a88571b760fbc2d286a10d3e0d9c2eb8647060a0c3c004465b98ea18ec2158dad0266332c0ca88c11b6a0fac6d5463b98ea2232215c6370b2610ac69f863b0cb6366468388c08cb718ec5e9865b123e0ad447b465b88b634fc696865b059a0ad440b465b899223242d28ba3037a316a31dc90b111a0ad45e988de885704cc5d5842b17462302215c6370c76116c09982cb0432) (ReplayFast.packedGroup 6 0x11d260bc11505591ef642482b70f790e161c28cdf09bd1cae0a1872a981f066425e4c01843e32124a8c45d12a12ffe05b815886e7145c1b94bf7843e08840ea429f8a0611e414f858e83672fa40f981b305151ab662b8cc68c6f0044356417d8c6e00920bbc2050ef2137a026c17702f901260238049009a27e25f1c16302ba27d2333c3f3088b16dc08384448117168c2478666806300c40454bd987e630ea5e4ccc508c22eee0208416976f288c1f68bb68907120c1654bb9878a1532399c4cd0e652ebe2a08c2488ff161423f4bad876a0cd25d3c50b0b8d2e0e010810a916b06fc45a4b81803a0c625bec47702712dd606183e496cb025c05183e481af035c0854ae9801e008418c495985362562556c1d317da2a7613b803f051917962f2854e94ab0d942454a51892a35d4242460f97d6183c6154a13820e049a18ec043063a07624fbc04303b12666318802501c20a323b9c4cf065613fa33cc2770ee619e24cbc595194615bc2b68b9a8e9b16743a6468d8aa61a3426c4995861611744bfcc4309bd25f626684fa92ef0dac24242c980a20b24069802483ef1f3c43582b310ad06d60da81f68c730a6c31c44e983c213a2450c4cd114125d62db872e92e7014c02882a892b30a64574495385320a5c54e49418b6e342a49ac05300a2162c2c182ae923f31e42734911824203c423a490187da237e65385bc915316d468548a58536109c57848a18a6630b239dc5b50a051c6e20f871b0e46113439d489f979e075a0a2c2cf02890eae24683aa8e6714bc3994887810a305a43bc5b1199d21862ca85d890bf010460e485b83920a2a18bc041062d2156085827d051921462378418908b0b34172484183922e8a41fc46f193512ce0c084b2906f15442b4483588ba117c4ab4833846e32120a8c03d00820542416c0a30a99209e034806f073520960b28a568c6f185431b410382060aba059c5b503de35b2045c0b30115207e08f8158902f07ac0dd48038b6a13fa3e8c0eb1af91f0e012813105911ede13f86248f5b16dc6e5416f942605ba3b9c1a90c491d3613b81e8834711740d1473f81d6336a399c5410a4d1cc607380448d1f01bc347417d82fa0b1a133c09304cd1bd627e8373172d1bc61b98db08dbf300424446b18132099a347c2f10049147e28f894687570eac1d146858b1a0a3233ec0970d1d19e60fa86248cd70f04198465d84ee33d232cc2b9056a1f4232ac5b50c2a163a321c2ef0c611906687885c8c7f35ac42d463b96a629545b146378b6e351a318c27b04fa009230ac2810c290e4601e83908c4f05ec093461585060092300ca01084e29122ebc3cb0969164639e8733091e1cba23ec47d0af311746de4557820e362422083fd0661147e1838970895302141cc44a3820e0aa224bc0e9052111fe2c682aa88fb25c422c89b087b736a42de43a992b2113c4be40cf819e03442c7439382e212a21c0c18f1abd06c61ba88c6832b215c15b87ce831322b43e182b910c1061e1e68c6082df16844c5414b8f6e1642091c5330ba503d603880f50246112c6e6814b02671174446412380e203d409181331b9a05bc45f4133800a01c422580f5033212f4091819509860ea424683d307b6052c0b781330b0225c42e9899d07260fbc0aa81590256036c1858bbb08f904ce0028195070225c4095899d07de303c23e4123800a112c0cc84bd0752130c1e984ab026606c40aa85810726174a07ac071024606240c380f508fd121e22b889681eb09fc07a418980e2048c0c4848708ba2f4c44344878246121c2db818917a622fc69780708313048c038818908ba2f4c4464189892e01c40918bd3090e16dc2258d2f1b0e062469f8d34892f01c409184870b6e112c5df8970890f01c40918bd3030e065e44684511135061e0918187090d062613f8005026606240cb82cb19960b1c1e980151b2d121e5e988c6831304cc0c48678830f01c42258bcd024701c40c380050896048a23fc457178a226a0c3cdcd030e01c422e8d60880b117422b8826871b117422b894c8347115c48041879b9a061c4634189800a36dc0c484c0830f00142338071089609c400285f30b32068c0c3812f03261bd21c0cccb07020b2a1b9c5b309f50c3e5d48c2a844f2ab44fb8341155101c6038859b061e174c1b9853b044e00140cc856509850dce1b9814b800a166c2e98199098612f41c783930752105c0aa83f507e6052a091cbc501d6064c09183579912054a1aac21906a90c3e0388227061e01c45e280710b3600141c6878d06ae089c0c98005097a130c1d483d709550e361c680710a762f6a1abc00507ea04cc665802306ad0e36038800501d6064c0ac807d04d9052e378814a87030054307412381d6048a1b9c46f00090d5e5d78c7109150d561a9851e8373025c16f41a3800a0e0c6db81890371052e0d1814b09790c3e2c68c2e84e3161c5df4227800a11bc03841b785de0cca0d1c41d071e12ea038cdcd118200140db807106ae1634138858104f209fc2e9822703460d543c688a307de13242e4859510ae0c3c43e435584f22232113c005036e0d5c2c085d304f216340cc853b044e0d521b0c3ef07da25d21abc1b718ea06c41aac88d1a8a228a0d8c1330cfa06c20dbc07106aa09e413f81b706c10c3e2d28578836f0dcc1aa8279061e0dcc1aa827f04f2)) (q (ReplayFast.packedGroup 6 0x115c38c42d380a2014c51b89350cba1cbc0bf805100a60aa416982770e4a0b3c1f68dc90c520b92360c055002e002c36086c70d861174191831b0d8a0c2c5964d9d95421c4c3a882b50e092a866ce870515421c4c15986dd189f1bcc591c21117452a8604f82df0b8216b42d7874b1542313c3824aa180aa2a8459183230df536760298051146e24d427c4d7d8f921442639c5371889313e0298051154f0a6414b8a9e9543014c0288a99954e2bba488c09f012a01440278c7503422444093495992b22a8414b8a9897e311445114be388462a8a403c5951aa51dd640382d10ee92f762d185a50df52dde573820314512d661208bda96af162c2c3858d08f213fa598c51709fd2c9e0788c730b1a1062590c30912fd1b8659086e1189e2912590ca53166e0cf45a54b11991235f2100c4c704012aee5268b5906822d12539c46918b11c9e5f887268763367445743ad8b3625244eb43a7874e0ec41d68b5694c72cec5a7833916c117be33e84c080c7018c2f747ad80d62ddc5308d4680cf16542cb895e80cb0194030806714e510965b9841a82fb1eb40be4423884a109c2118b1e884b2c842128b268e9b01bc3a68d9094c3163c201c403080200923a6c2fd0e991f9653187e514c20dfc55d4635817e0b9c136434f8b96354a100c6730c6a19ec26e834f0402139a42cc5b117b91db642c82cf0ed918063008a5893e72f8c501815f13e5087629984d5043a149a49cc4b707c1249e493830b12712a4e59f8b110a362cc20b4c16102d22a4a553c29b154d373e3e781bf1021110e1fd84429b97134c1b5852c8bcf05e40b682e90bcd30d606183e6828b30d40a24231859a06fc1184dc78842108c5504ced898e33b240bc21d09aa205a6e2cd630a0536f61e78558970300345c04dbb8042004c07c48c991920adc3eb4dad8386072c0124cbb815232ea6c2cd8510b1035606a8a4e9b1f038c07780249a63300c6d64c718b4231c2080c0c302012fbe11c8d8e8ccf119433347738b661dca0b7c5bb02dd2ebe2978bae97930fcc5e44bcb8b5a34c2044c5c901111a6600786988cbb167432e475d85021d72595c2ef05f2106a39ccb970e720e6257bc03f179528e61d98bee946f161457b45f98bf228e41a1833f067628da2fcc5f916560d241a28a3e96572cac1a58a328bf317e459646ad861a116c3564db781e2343a6dac5930d6a2f54316856f19d936c6337859319da15cc2ec447b896211ec1e48353072930c61f68c3096df0f242ac414982922dba6d6cb7b0009369e2d58323098e07842734da590ca288a6cdcbd50b7a15cc67b4d9783e206ea274c5ab064613a261bc597186d11b623684189b2b21946994d5988da2f3464ac0d70eca106234bc69718812e360758128948311bc617460586721812508cb8d082d22fe1998b4e90cb356426c47c98b5a2efa302c4c709c917e65208b468bd328441f284ba8bbf22fc3e482b910c90c9638688c683c726f44e1853f1381011e03080470bf104061dc8c94800f02a401380590bbe17d43028061008e05a41d780ff084e17a4003810103c60c926c8ca9d133136362a78524971b12ec5c684bc9b1308840dd4d8782ea0b7a138c271051535f601881209aef0b5c13f8c469aeb2f3c60a80ed17d935ae5a086b69acf030c2fd492b86160c244954d5f87da168c46f4c5f83e21eda2adc55b0ba5190e02a86429557165c62f437b946e0dec51a47e594c62aaa3efcd5f0fca1f7a6b1cc1f065d1f9618387e49ac3010435e4d5f86161f926adc5091a25353e35a857309b135365b08b3b068e295a068c0d11acd126624c84c1076a11026a5c457064636445eb442b84ee1d342154d47819a04e26a2c1ef0f6d309e61388909433081410181ff143134fe26a8cea9a73007c00781d4846308c426d4d3598a22efc06d844b082134be50a84af14b114861f983f701650db62978baf0e660db42904d2d820a09fc6a54d218626106a54eca9d18290a3e13b80ed051d34662b8856d186d227e01280e1113d345e13b86249a2b09dc60a8bcf055600fc6504991891e2642156c5850b1a0ab2520ca39068e2902346c4c70d192e460618b909a1f1194625423385a208ca683c53f0aa50d5e1ab812099eb0b344304cf18a66087c2954ceb86ca3042670c02516e60a5266fc5310a720012254c5390951336e29c839c994f15242a783bf0a55020603480810f850e2e1c58c9c993712bc2484bef870e0f9227bc0c317dd13ce27984f70b1d32660d582370445000e0578002992b157c1f34c8f8146025c1f34c8d846e09aa527c17902150ac602780bb01490926158824885db109c176407b80f6056251cca4f14720d045994a4f86720cf45274c79886e10bc2c74c71898e139a632c5b7088515ee2bd8581055d00de01b805e95db0bc418d4ae1826a2b824bec54112f9081656f82051449254e4a98aec98b70b2c0ba82c498b306342604c4f86820ce451e4c4d8022008c18d4c4380de01b435b4c0987da11442054ba580d201b460446df813a026c037806b0dbd2bfe2998ba48d23161c57f467f84fe1a422f5c06d00d63162096c67f0bd604b261ec5a3188633ba61dc19101d6320a1aec35d092a12125fbcba318a200fc5fb4c398a062e5c29245e1892a12fa03bc5e100ed30b62ce8599118d30a61af8524984f0f4444b4c25833e) (q (ReplayFast.packedGroup 6 0x2842221c49308851a5e0cc8cc10d2e303a38dc54701491c662128baa8e27097c052470f81e23122383c0f1179d1c1612a80a486fb05042964015802a0df41bc837f13c9148e5b7852281e703cc363470196561a42290c5890a411bee2c4858d1b891be60ba8d92884b04e46a38d39052108c603982308017002c21246f380161eb2374c00b14c1100e005840282fb002c0be46e780161d32371c00b15ed1b760058dac8db7002c6c746d18016364234bc00b0d2d098e00582628d9f002c6b546cb8016227a068c00b01a1196e005865a8cc7002c331442b801610aa364c00b1741020600580808bef002c2fb42498016092227bc00b09ed1b1e0058ce08cab002c32a46c5801636ca361c00b1a79183e005860e8d83002c4cc46bf80161f0a1c0c00b07011a3e005868e8d5b002c5f54631801618c2004c00b001118560058614860b002c18246298016273a2eec00b172916460058bfa8af7002c5d844478016111a052c00b0149009600580248adf002c5b9450183020b3c6b944b1972e140a24bc00b09ee2ed21f3c30d07ce0f8a244c59d04ee358a20ac30d0d5a0f9e2b78571045a13621f1ca5d198d0dee29c808504890b960f78d1680f3002c52a8137187e0d9429782c31ad614a45ca83dd00f20e6216ac21f10e233c2169c2d305862952169c53106ca33ac29484cd0d710afe61f858906ca33ac16184888453002c2018977004907462b98cf717ad05060058b4081431004242409f81c20256005822880ab002c0e2830509a62982027c1a1151500a61888416802f07c416a401586f62782005c9350de6013c3638029091a2f044ff814108e2005c37d8055001617042c282bf0b21002e027809f001600542858d0c80ab1cf405080950e5a0f9c1e88abd05362ae43654053867a2bca00bc04f0d8e0504238804f005227fc2cc870507c61c9402a8053002e002c18d87450d960c2c4524141809e1b1c39e81bd0f9236bc59380db02821c943a5874518fe31ea0a0c04f17821cba05ac4cb016901462e58cdc809f1d44172873d05a605040e886d108aa168c2de86a10c8e013c06d84970d81013e17282d300a2013c4b984750249074662781d085cb0744172821117461d4416986bf089610542bd80db0d8a1ba4350864708220c2c3a244158b7a168c39742e582821d44169857b01b61afc22586c50da2357c36742d385ca1c3c392875103a21cf422d86f305a610542de86a1013e12c41e8850104c2094c10886c90dc60a4416880db07d221843a045018de614040e844b18ea2074422d84150b7a1aa433484b1091a1c0414582110a0314046224415928217721f4c56d0aea237a0e8c1d1013e050436d825300a6013c10b800b002a07641f4844b0d850fa604f814103a21b6c02782610142015435f8c350d05074602a804f002e002c0e886f3164e1afc39e845f063620920e8c09f0de6112c0a080a100aa013c00b800b0c521b9c23484650e7a074406d83e904c20c6c61a86e083a31b9c234873d08ca112c3798629013e05040508017001610541f48261063630d40e844158dce11a40a086dd013e028402a804f002e098461a84150dc11b9e22586f30c522f745e18ba3037a1c944ca87448c532f3c60a89411152036c07886288dcb14c462242bf8142005c24282bf18891b2e02a8051009e1c1c113871315690fa60278051024205fc092844b0d960a34380848d07d217762d287048af7027c028804f033e04820e8c055009e27ac5478a8d067a27ba0a0c09f03a207f400b800b002a15ec12d86e50e86075438c81bf0a022f6c2e98723063605022bdc1fd00a6013c00580150a2e286448881d683a317740e882e588d21afa0e8c2b703a20b9437d89751a150b964b985dd013e067c15b804f00a2048406d82e50b4615ec48086f88af70adc0e881fd12223052287c5130dc10746373857b0ba6074429b850e8bbb25cc39d841f0e3611d42d1873d1b5e036c39285dd18f51cee4b9809f00a2013c4bf8475056e1cec093497f856e1c140298d170de51c3e23284970e1d25ce5e186f29223002c00a8911188924d65d186f2922309040ea473b8df60b9c4b9470180aa014438041d183fa0254029804f0016005413581d10ac62862394cc6b00091c7629a8c448af7014c028857a8a1f24d40fe80a100aa014c02785330482153450c873b0a1d0b4e04f8051009e06441694719813e014c027800b002a343450c4713868e27e237fc30b098e3652363c4730d7d1b1623786bf813e0144027819f024d197629f85548847108c552449781e21bca169c0e90241027e38986f305a6112c32e86c50b260ad437f86c7092e027c37c82791746314463a81bd01b61afc1678d1912fd1b1e38986c5056a197437f830306161be404fcaa105a61bcc04f809500a2013c237846501e22444090858d18c6068224bc7130d8a0ad432e86f305a6112c37f809f012a014402780170016105418d812108de11940d08bdd092e06f44bf46c595420b4c22586f30d872e8c6288bc3037a036c391874306163744208465d95421bcc169875118a2036c5d1805100a622a451b89350cba112c5e186298e962f5c350866f0c8e18a2360c6d118121b3a314c1bd18fa1ca4604871c85a71bcc55087131b3a0144027812717a62f0c3a888a900a2014c51b89350cba1b0416982e588ba) (ReplayFast.packedGroup 6 0x9ac17380d501c22784144883304d6073c0e38be90b5a167414f8d631af217ac32d429f8b3a02745cf865b183e0a7a06ac28d01aa04824f0c1850a21016602c820300a7014c1a3834115e1014e0298afa8e1327844f3833913c506164c88708816302bc0c24059858218842f18059197602c453e833d14f127d61a3833d15691cde16086210bc61cdc65d89f493bf27cc160861b0bea274c31780ab030927762f18621058125ee020804305211c264bd8b3503fa0b8410d825f058218842f18b230b8e170412985eb0a9216142c38583010e20a4145828d023a2ea43848c8f175a17dc180470993b628345cb870893b732ec541834714f509c6138811d052118be4ed89df0c5e27724bdcb35036e0c540fe82e10436097c12982c1010e0c6c310802305e2178c5018253166a07f42e385c10a92161c146811d044625ec5068a67997629860f68341150528365268a290a36296a501ca03042209c2501c5bf14c127d6534834114cd274e4fa8a0d0c5e280a349c3d10d251b5e0b286d6935f0edc25e49a3818609aa1b8c53b06e20e5a4cfcb6d162e146c5ae431186822d9a0f6cb55168a146c58940f783da105c20c831101ca03dc04a499b8a7e262a4abc957135d19163308644932321dc2398271041e233a4c1c971132626ec1f68daa92f70e3c2f949579322266a14fc59d0a060a7c5588cd08d271a4c2ac494d91b21f9c0f089629253083c50948239b0234744ab45ef8bde25ec4ab89a30dfe267a3c4c30b1ba234ca2f7c3d10ab21a2c32385ef18f625aa2f7c94d19d2260a2cbc5970d2a19cc18584d90aee1dc2221c5b708d2041c22140b9993a02e42f7465581d6208a0f4c1e90cb619521bfc5a308aa2f521bcc37906fe2a021ecc3d917a91a8e35086a30cde1e22474c09304dd148e03680690489063e181852280f7063c03d476d9a4a0f8c3b6481d903a21fc22a88809073024c1364831837a2e8a415c2cb18b6351a411c19302b201fc6418a4108de33cc20e4819891e11ea3fdc3cb10f11ee63dc81bf0ff520564b18ced12511e9e1e88d068ec30b3c16687608f3f1c743af479d86660be420b46058a7e181468340f78b1a03da3c9c005028d1d362378696813f09e404f445b88de1d3220ac45b08291e161d2878481171154045401789a2005a150c49b14e5019e2c9806681ab0a8406a429587ee0a52365c6cb03ad1e262ca8d4e8ad715ac68c442b8b3a10aa307c5eb0c1d1e160b08c9a8d8b115c61e42c99b060b221bdcd830d8902d62d380b486ab0dec1aa888685071e444598a8d05062f0c4a84283951a37341418bc310822e8c6288785037a036c2de86a10c8e1e4c18f87888f271e4c3ce8c0905a220c23c4c6470f121e7c1688ce710551e162d185a5102a0b443c2479f90720b443d3479583460b34202479190820a0c13c8c750ed11e263ca8c090f3d1e1e40d82d10f111d7e3af878705a220623afc2cd059e1d7a3b4c7690f220b44411428390820a0a3a2cb3d16a60cf452c4235862a08d43a2830b13a51bce18588ca87f335fc1c6428387f22e8c2f58bcf038a09dc2da81ef02060a3c5e9859d0506196c3798cca821309dc2da81ef055e167408485cf06090fe654688e917862e8c0de83f912a3115c4a8468581e21a144284a8d8bd61cf2530c2790b3a1af46b081cd052103de13d80f71a4218c2478cb150c222c2a414c63111e10fe64cb874517a907b62c683f907ee02520ddc1ed03751e4e41482d10f250d5e0c8835691e31b0400f8094813f027c62848cf833e33340bcca8b02f2049a10dc1cd192d06ee10d81ba8ec71d8c2b7481d88b6114444847b5833e04a23cec79318121e723c5c1290196049a3b1c21b14c104b61dc854c819303240964135826a122a3a0c2790e8231422b8c58116ad0f662b885a50b4236fc46783d911e11d663b1881d0f151d563da8759059a1d5238ccba304f21c62530c1ed1a05232604c857a8ed30b3c3b446598cb223223b4c2cd0ed1295613c8ba3146e361c5d54a3784f22e8c5d482c49423088c4f749ff8316049a4f7c2d918551c8e249872293d714e45ed480d90ce0b3440649e5978a03ac0c881591622054a4e7c46507e600a436d8d0e903b0b4440e49998aea10223dac2d1059e1ed2187c2d9061d252e22b845d1295240e22e890289f7196c27d497f85b215ea4bbc2e9031615ea4bac03102b124d62b7893492e712fc08d84ba9283043c51b493b812e09aa49ac6db10a124461e28cbe92030f7c1eb8c128eb71d6c16787d68dab041416e82a887bb0f741ea80a48343026405181a08723166c075819308de107426186d5072205623b1c2cd059e1d8a390cd030015004e011801303a90ab6156872091bf11bc5fa483d824200dc20d47a98f5220f4039893a807b00f40ac48a98b360fd42c748a5822a0aba44fc10505511d2e16e80a481ef03dc3a548718f86106420b83110db51f0e1fb856f0db60c4c20e47ad89a2162426786db08311d465e487508ed72eec20c475186323062079c0eb01e51a961fa86a48e9b064c5c6474b81ca0092141c5b503de040c2ce828f0855040e14181028d4b166c3b586a48e8b17244db428f839a0a3a3a1c277179e1d06223828a8e7b314413c828b038a07342ce873b81a20384331472f86d633c2391c3f30e451cb6181872588c23062391ccc508c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2048c0af02b6334c64f85c10b0a344c2dd823f04ca0ba412d8ba9007e0b8430181751a8e02442f78b97190e1212054ca25145228544f48a010c02091c055829b0bd9000650d873705820004013861b0bea18ec53280ff14fd02466a3847700d602941cf855f0b222eb41ea85f70092072418b82eb012228945068a010c020a6c47240918122080c160861b0c42182c2f18cbb14ca18e453b409180ca29bc5868ad116062b9c58780a902c2146c1ad824b012107263078a0d144a253451e8a4514b60c1c0e4460f8c1e080c3ef8a93165e2cfc27187f28c1f2be419e8b008c0702bc12d8289175517be07d86e08bc3083c148803304c22f9a275cbcf0bdd10b61cb8203061e0a6c3f287e30fb210b43ed437194422bd41a38b04861f080c30882bb0c42178c65d8a71068e29d2141c0ab0c0507262718926830b061414d82971545061654d8aea82b702bc2ce85630ba5053614d88cc815f02bc5d140d9841e1aaa057c20f174602bc06c8ccd033e035412f82530bd60a242ce830f1756183c0c285e11a8d02be5d180af10460dc423a80d90da613ac0e481c5043607f41708279061e2eac6288a8b0eca05345608a810bc6188416082bb0506056a275c1fd05c20a4c15d86210bc608fc54043718da602bc1b8405380a613aa369cba304220362058c0b114ad17be42a812481b303645d1438d871a270206cc0d914f2049c0948a6102f22fca06ccba301b225ec2f780fb81f60c6a2f7c0d919f20c5206cc0af0b3a03642f785bb08ea33340cf80d5051229a4135809901861b8419a8d630b6a23dc15b87f48bdf06f405785ef131a25a43c489b48bdf0364057847306e3334c2e08587051a036c2f789be81b3036428b85110b5a11cc69c859d178e17ac13c830f175600fc2ff87190586196c24186e906e2174a267c19b04d512b65e78277155a044415740d98a22145c2d681cf0b3a2f1c2f5827901c217fc3a0865b0b1e0b6420080d90d990e2659d8a57104a0d1c5d68b6085e3146c5b542db868e2e1c5b04167944e28844fe8167145d02be0578165841e2e8a096c29b158102be0578ba281630a4c5d482a51616080c47840af815e16ec170812d0162062c0cd819f129211d453c81fd050607340e281c9010e2a042f1862105760a4c2f588290042042c560815b853607ec58540b1815e04b40ad80b1024e254452b8ad903fa0b8411f8207150a326435d88f1159a0a4c64440b182b607240e281cd015e0a0c0fe812d0b760b842ce8475199a08fc06a8ba9051202c418a86bd15da06dc622838f097e2ee42dc8a0d05260aec31085e314cd02c62dd8475199a0354070825f050607f4096859d016205920c2c5d3001214ea0b2c5b90a92122437085d30a760e245068a93067a07b2058c5bb08ea333406a8111025a0b8414982db0a9202c437082bb172e188450685e313b502c615d86210bc6187c30384ad096e17dc4cf81690161056e057859d02b6049c094878b051200fc0b28ccd119e0a9c35e818504d6030c5fa4185919e04b40e382f112a220920b2c15b025200fc3c58127015e04b42dd82e11292295c0b2874917da2c5458582030c220a4c14b8a4f165105963c58129024e02bc09685bb129200fc144859d046e2c540b2831b0d7a2bb41778b5b030a146c341854b16d506162da8a4f17e5056e057812d0b7611d466680d5007e29a40ea826b17da008c0618a7306360ccc370412d8b7614341418516815f02bc5d140b181622832057ca1d039a07140e48983199a067c107820701aa2ea414480af0ca2233a057c2e1033e333406a84ad03fa0b0430f860713c20614088812d03c6152456d8ac314b602bc369412d833e333406a80e104be021c4f0815b13c204b20adcb9f065e153427e412d895a07f4170859d099e2a3c096831505de311427e838f177212fa096c585003a0b0431085e30c3e181c4ee8aa1025a2e5c3438a0d02b602c665d80b114d5260e0c2898313612a9610380a5065213f408086829543133c27e8d5706012a3e24484fe9503295c65d8a84943b287453cc19b05ce32346154a1d841e29e450e8ccd01aa00fc4f08a6903aa09ac011809901860c6c19786e0943b0b840c289e1041e252423a8a57193e28745858293040632644784a7993c206145308ab1143a333406a803f14d229ce0ea826b004606bc04c8c8b0de129a62ce8a1e93bb1b845cb84f513ba2832530cc991909287e12085d282cb252423a8b3b14ae0d1c5b08165076b0ed461a49e193c22e8a50ec475140705e417449e184222782355c6ab052127860c285168913307c5cf8d6285e309dc2ce8489183e2e7a14fc1270bce2a2a138c9e114190616170818504e20a7c2e0858705160a3401f8d1319a62c1c2a485c71322046c11f86e905e2280c5768c991419280e3708b97066a02646468a0c85e300fc2a48a0317520bc250dc20316020d045844a03846e0bc64ee81b706360bc453089e1004e1cda4eec6e1172e27844ee89da93c3080c5bb8b0f0a362c0a374c3e1018633e41354271841e09c2275c4eb143d0a7e5d189e10b5a2efc14f85ff178d0a7e17380d501da03844f08185053e024c04c82590cb62fb40ea802319162f2a275ca1b0672287214fc9e10b5a0b9c06a8289030a323413581c7039e0a7c275859d0b1e153404e80a30dd20364165429f830a) (ReplayFast.packedGroup 6 0x11c1f08001009217ac12f814f061e2f0c13d81c5039a0844090824b05f7167463c82fb0d81048600082890c620c9c12580a50872062c090427b8a1a09ea187c04707c22f0c048814f008e1432178c2f1089109ee145821704f607ea0f9c28b01da18c20a7c06d0091024618a86e080db2a34000404998a201b40238bc3012200fc144804901c2053c000859d038e340400e8c1f064e1b0c21b843d13fd012618a8048812314540f9809080db01b462842fd8786000421c8121017e062c13580a515fe15320cdc937128a0f2c4d6406d9786011c1f08517062a02440f98ab1007e0a2407082fd00020cb43b9804707c216741258c790336196c278836f00da09c43a742fd8a2e1b820f9c28b143209ec0f9414f8582053a003cb0914a62a0c55f8b4b000e2d8a048c3e1062a1f7c0488b3685e3044421f42a78a2e15c20a7c0130661011e0008bc10002098412d80470b6e345417385b7182a12b4509408d821a046c2204047811a028c000825b0bd609845d18c51007e011c1dd83270d8206b46118424808f00042f5808d014631445d1803f04f2053c0708047093a0a9c6a381410d99011e046814f008e16742ad83c6829f00042f5808d18a22e8c01f826103662f0c02383bf01c22bb428785b30cb6140a046cc510bd625dc178826504b617ac0528bc3008e0234130800105c216741738175188a156c18a856302f210dc21780ed01c211e427d8331002628640a742f19786011c62283150ac61b82153c0a3078a12746a38c910d99091e4bd8642808f16741534003933e05a4123804714d6000c5324247849e091c58c42ed898612f40618565076e0f9216dcb5b05e22c52160c09904d5031e06381c0854f15941f042a5835e31e214fcad706822b52125c6830d6605e2113c6d71049035606a8a00833716cc2668c7909fd060e1d783a5147d0126289804881d31b9416c800901d105e66a6817906920d145294179947a0d2c59b40e9827a124c25f409181220f2c1e887e081231fbc1e687dc800300046598090800303a40004091800206440748090827b09e46658a111a8d036659d882505b6295a06acabf068e2aca000cbc3000102c614d802b844e27d438189f8802f024c13540019746083c000401580de0d8c4144001974600ac13080b10056086c00b8001002a03540cf818b129217ac41480cf04be1a0c55281b70711035600a82e90ca205e2064c3e5077217dc04e837c802b00ac000820704be02c40e2821b03fa005c23a8c250dca3334048831501c204442f5882905c2005406486e1190e12fa064c23f07ca2eb449c8b6507720da43a282291a8e035406c8a25148a28045268a5b1416138c06440d9867a2b5456586bb14fd005600a86e106521ab200ac3e516ca1a1c1dc84fc8003005c4c8802b043602c42f58829019e171c2e08587051a04442ff811b05d6160c59a85bb040e08fc12f81fd0a320b8400a831515da06dc1bb85310e6a30446c685dd05860e7c00082c10c3a186c30f86130bea181c1ac89d313be292c2578a48802b14643708b97066a324c160852d073e187430d861f0c420b0c30985f50c0e178c4ed89d3002a18bc4f980ab06b2060c09e8a06819f0f84080873481630844015c0d9174600ac06780b101c203b400b852f0496066c0c5825b015e1b2400d81d4849700ac06780b101c203b400b852f04b60ba405785430abe150419a82a504960a7a152c06d12fd0a7e35b84d503a9092e57686e081af29641018b0c819f005c0158ba301ae033c0c58c2509d600fc070852f04b6157405740d7974614bc067819b03162f1c08d8bbf0b062b743648bf70a4d033e297809104b6157401f80e1015f1d240ad402b974617ac00b8c51007e03840a0802b172e09e42ce8bf70a5a0c5c649402b8bd6005c628803f01c2050401582790b3a2fdc4f782cb1a8e33ac18a85d30a66268c3704059994e149a024c3e10dc100ae13c80170a320b842ce85170a2216ec27084cd0b5a31445fb8bbf0b1e00fc0678d61185627bc1658c8501ae120409c8be9057e264408d80af08ee120c200808f07c214b46b2806500a600ac00a87090e16092c02c80490fbd092e51d871f148501260248161075601640e481df05360a0c25789fa83931bcc4664059844e28cc1768a348057014c02c830f004e00ac14d8a5e82cf02fc135415b8a4e14a40378140815f13342998aff088e0bf4295404180820c6a00bc0af0bc2005c5d1414f8fbe03565698ac714f61aec51e4017815e056c0588261002d02c614685870b8202440c5819f08ea13aa048c0d505d1005e0ad80af01b600fc07080170316067c08d810d0b8e252412d814f0122328464c80b101f60e22058cd830af60b84270865b0a8a13f437a83210d0e0ca42b486c102ce14d46e1842d06e1024617380178512038401f815b015e0b842ce825b05d22ea413280910b8e049c14f85e7002e02c44a481c90a9615441e284c08393171c4a48bf5175a0e342fb81ed0686283200bc2a7054a005c2af83170d05005e27e8017091102462ce80af0122056c12d8565039200fc25f84310bdd0726057815b04b602445d98289007e16742b281c9062e092a07fc0ff07560e8c1d08b62862f359427a8c1e849702bc12d815b007e16742b285ee839313f425f83c103aa008c19740918222024423a40ff9436)) (q (ReplayFast.packedGroup 6 0x2c8c2f5809f0042008c4208279000216740a6822700ba02c45b283e501520ecc1db80a08163298c0588b37067e2cba0a6c11d0dc2174c5b284b7035214ea027c841000216740278c6b14a904b646588d519da235a029c9d916760f6428f402b825a014c015814d05361044325864d0ce61aa41ed84df11e504b618a810100a600ac0bc829b1196235446b88dd03a236d2047cbaf14a9013e420821b011e2e8c0de85eb013e00840118c51178609e4000859d02ca07ec096804f02d2307c2d78335190e028c52a81a9845202a20b4c3e1062a024408e810f0b8a16bc0b483e114c6116422780b112620ea40c5c3cd166d05a61f0831514c602c457c8ab3053605a2058c34506762d2a027c00110822e8c2f5809f04f2167410980b1183e16bc2df83350132028c02740b187c22f0c18a85f917860c5462880db174606f422585bf0222062c0588d350c9619cc26f875915561ea44e440b187c20c540b480b100a505a6409816911b5062e1f0831503160536029802b06160c1c0a6418b87c20c540bcc05300560a6c465830911a904b61f085eb013e008c13c816503f62f0c420821b011e31440bc83150316092c087847d062a298c5b08b3b161631a41bc812d0391062e08e847505f61b820bcc1650a1905a646588d511a61e0c03983cf070905965e18c510bd6027c13c859d02ca14242d68b93062a0f8460f811d0dc1059e4178b7f12a905962f5873d17462f0c18a83e108ea2524108820f1a9904d620081350149055e6028126829f14340f18549167d04f62398ba68273165435a8d7f173a18b41858814808f011c4db412186120c2c49640398072210a08dc7590ebe0f9c080c7610f0d03ee65180fa81ff0b44166878e81f70fa44b040f798062952074cb25145e0d0458f40cf8b2a2e6a057c09704d902a609c8382811b08ac61b4065932626c44b8844d00c901b6186834e807326744a380390f6101964e0894712e217544dd40599b961ae4114404989a614b2023c53f136500e62e58232800f0ef4296400182ca0002001c53100b100066e68003033e000400180070bd60ba42348127120217ea003cba314d2000c000800708d21ed2003c0030002001c01c82e71ace09aa003cba30bd6000c00081c500720b9c003804701d20c52023cba30bd600e417382110006097c0e2803f000211a4360812718260c9c113404388c21c9417787508073333400140078002167423080f708c20bb2001c0011782001c12d8003182a001c0e380470a7230cc0008a9d196219e413b859d0b9e1b2a003c00100062a7460a80070006000460a82071a2d001e5f68d168007001c001804704c2096c2f5804318d200e4148828d047e091c03283968073010c003825b04c2011c0018bc300722e8c01f804900cb004c60d404998d203ec1cb404398a2001c130825b0bd6000c000832d0af6179c023859d0072010c01f828903aa062c152812680870004195832d0b6617ac13085350b3a0a2c2c6858b048e11e41ce856702021bc2003c0031786011c00083b50092001c148828d156208fc2c5827d048e0e5c17b8c69060a145c1b982fd02f1001e0238bc300060ed4024800718d22e8c11f803f00850126006806900de010e1798396800f000c5e18047000216742d9832d065630d400381f3047e00fc14480430d7a336a021c289007e167469c865b0cc631e421d8167024d001e00180010b662f0c2ce8007051635840e281cd04220bec0bc40078002000c195821b0c61000e001871d008d000e2f5804900da145409080030086073c003400398a204845e185eb009201b428a8047015e000c18d8447000f1b841608c348007004c29c80010b06161428a80db160e0b8411f8259046e01646538007191e30d45c885f7073e33ec04683011a8e0c0c0018271138220d41ed86a10c8e104415b88d880071fd40f68a0d06860b6c088800314de2b1435d8ad0800f004c11b823f00021b8457680650d06033c088811b08660e9c07f80a90fea001c1a081ec815f2f0c09082890bd6012403680e1008e00042ce8d61027a1b8c22383fb0b3a08fc1608c35072e35542a78531015d04f66b083fd19fe0bc411f8b91072d04862f5804900da011c000859d05220a2c2c68587036a03b41788631091a145450c8b910d721cd406781e30fee1fd46d485c302ad033e5aa831114b501b62f58049008e01b4000858304f20a2c146803f1052071442d81fd04be2ac411f813d019e0054090413d946e04f467d86ac82430bac2868377083e146429887351b1a1ae41cf808d0d0618ec08881691576001c1ac863d0cbe12443c2829f1a5d01b65e185eb009209e4145828d007e143400081c501a216746b082f117221b82024c0470e3a00042d9806d0092053c146803f024206bc0d48b30829f01b415341218b3a0a2439d4049854e0a2a023c001178200040248c15029e048433c8001008e0f840248c15179e2a740a7812104f609dc2ce8d1709e610bc277824a84f709dc2db859d183e0fcc0728b990dc634045c0851709e6329421c8178824309dc00085b70b3a307c54e8c15186607140908d010cd600641ff869905f631920a7c001009216dc13b8a9d008e0f842ce8bc3183a1b840238517009200042db8277153a011c1f0859d024214345e18c1d0dc104861728000809301245e080008093) (q (ReplayFast.packedGroup 6 0x6a45d78b930a0603fc03380a10a7a151c02c86950bb601944a4808d12e1019626083c90aa6270a00ac01500560744689821b045600560158c15002a081c3db405580120e6200ac0150e3a015200ac27918ea00e40158c33182a06f45e780db04f20004050801504e62eac0958bc3012201940444091805630540e28bcf186609e400a81a900aa17ac0e68403031600e40f1854905260d74048874b0012067404f81110985027e0ce805d014e07f42868adb1586296c15e815f0c4603f2048c02b1866305400a81c5044630aa00ac02b186630540e685eb00aa14c404f801509a60242036c21f10550196033869b0d6a193431681c900ca051463e89a480cb1e5c3d08c7b0f45015602a8bd30055015601c80010b3a17ac13c8ba318a2216c0de81c5039a036c0728403005601542db817d00ca135c60f8bc3088a112c235851f0142019c1398aab04690196015806d00ab00ac62880db174606f401c80551786035407d8d2900c903ee5e180d5174609e442d8055175631442f580e5026e0c1401580db037a00e42ce80650b62217c60f817907c2014a06acc510bd6039401581ed03e600e402a8bc3005621dc18a851f029d01565e18ba3039a17ac0e280e504f231442ce809f01c20dac02a8229062a321c06a40e584f2314407d802b0b622e8c0e2885b035217ac04f8d29039a039443b859d183e217c5e6817987c2047408882af04121b82072c5eb01ca15bc0a084f9005503ee13c8c51105608645d1885b01b606f401c8001178603fc033851f014203ec0bc86951076185c117423582f2257a119c5eb080508ae2d88277055e04445e641c9930a257c63d89a082f31a6c34a864d0ce613742bb84c7081e259209cc98912ca11344d240fb80ce03ea044c921122e022448d40fb922e05e448440399082000401c80fb0a0e1e4401585b503de25f207dc0390b3a00ac13b81c90bd62e8c6288bab038a07340668025031603ec2db8cff049204e429a83dd072904e60158bd31786072401580fb0b6e31445d18277175603342f581cd038a00942ce8c1f01a206f40008d17088a082422582350ed22f5409c8c6681f700e42ce878d178600ac5e9802b0072072413b8ba3038a062c62885eb01b606f400081a901f607ce0f983df07ae02920f9c973092a098a07dc16f0b7625240f9875901f5059e00681668437082460a4211864631c20f9c5bd0d42191c337831f18fa261c49e8d2312c501b603685eb0042027a0e4c1c90056073401c81d101c207cc2f5809f0daa08442a182628423050436a852f0a4a0da413141f3840e07220f6c2dd15c1059e00e831b104d01b614782770b3a345c2f581eb028205f202cc67d0956177444f403980561c1c01c802b00b207bc13b862512a1016602c8039089600ac13b859d17a60a3c2f58ba318a2027c0e281a9080601b42db8c1f088901b602c8ba3037a00e4000879507f2252a02cc59d005609dc01c85eb174631440e281cd037a00045e9809f09a605f402c813f043201b4298801501231cd46c680910772021c1cc406d8f2a164c4a5816708a2262c499806d12f101660008039005609dc2f5859d174607340e2809f09a605f43ca85eb174607340e28001007216740158277013e134c0be81a318a203842c981ed0ba2186402c840483db2e8c0de85731296101426d86770c3201665d181bd0bd608bc10c805883a32f3c015403980561c1c01c41c9982a00aa01cc02b17a600e20dac3c51b1900e65d1800118a2036c0de876901f615ac01c414d923a1eac0a68145135103fe2e5899c814303fc05088208353332c0c58d46814303fc050418b8446316a044c91d011220820bcc91b11fa0c346a94169858a316c16f4165878a12aa0a6c91d059e1eaa09ec4191896161433a413599262eb42b4412d82da3252093c627151503de6bd839a805737340154047808e26e2027c30b009d03562c28583060102a634a8aab0ee219cc20340918132153a047c031103d014e2fc82130161013e4b78d3b12d5012602e819d024d00ae000802b1082167407b4039932e2582015c04f1082086c2f5809f004209e4000859d00560bdc60f814d0092171c0548039011e16e201ccbc3174606f42f585b31686295436782190b8e019c029803908ba040404880af8b962552048c45d0d2a19cc09682b5120631f448240538b8e0c54048805281532f0c027802b029a01242e382790b3a17ac04f8c1f05ee2e8c010821b000202a42dc8329041e2dd412540a9968602a45b282a08093013c015814d04f216742f5809f183e167c17c82f718a2036c5d181bd1786210400081fd08e60474088813d184213cc194808f08960c5401080af070602a424289390ba614ec02481350586029c06a86710eb21d7c08d81210315035607d851f01aa28f457c824d163503ee07d8bd4829b09e42ce85eb013e307c17c82f700420004276813d02ca119c5d68335029a294405441658a1a16e42b082a1168602a209ec46908e616e2050c2cf0ecd02463cf8101060e2cea015c0a1009e00ac2ce85650bd6027c010827900020534054840114a2098a015c02b014231445e1859d023a1594048402b809e028409e8bc3062a2e8c0de8c51108200042ce85070426082401585610bf105360268c5880570c5406d844b0222158401540a197860c540278c510436) (ReplayFast.packedGroup 6 0x41437c82a883e700540de81c30396002c18184df0ce61a9c69b407b81d601ea044c53315fe1c6c044419584a600540ca80ef0b6a07bc084853902ce1b540da81bb832e34dc35085950376349c0f941bb99ce34920dac5390112151c38241a9819217620ccc19702c608ac1f38d24832b03bc4f5816482eb19fc237802903de16d4081859b0f5a1b7413f81bb0f86163a0b2c67f00a2072c0e181ef0b6a040c2cd86dd0ade2e120b1c051037a03fc4cb40ef8b76095c2864045810603bc189804482a703fc02881bd039205462de86a10cde04c20a2c8ab112e30c44444141911222140c78714826331f43bb899682130054695828f10f9039e02881bd039220743b689968193172c4514025899a15045d7802506be0e0203ec06b003a02744138151063501d60da852480e3047408f8c82804b09d4098802480770004003c00704a60652003c0750076279403e869708d2001c1308108800f00ec03e80750d2e023c234844b188233044f2814504be0d5c0d480df01ce05d438982c300e203240a08bb50bba001a03ec03b00ea27940a780758076058c50b874d02c600ec07581911ade09d414a8cd702a601f414285310262088c0978141004a0b0c03a8ca682c7092c132803b0d2e3104660819904ea11a407a813105b2058c0a0802502ca08fa132c03b032200ec142826500760a94098c13101be054a152c03b195e09d41428141004a14f445788c51aa22232150c53106be0ee41ca4285800a00ea13dc82d09ee355c25440258e6a0a74110802480eb1c6c03a427581ce09d203ac53100ea1492132c5310afa310c13282d911920b6462185310d5a1b24614426598d616041638265025e14c42be8c430d9230a42bd4271804635a2111c2850d7d086e1118942813f086c49f403b807602562dd809f0cb100ee000803b02661bdc314827a8077215c2d2803b0dee09c431488af0b7a1a9c2ed809484e322340ca827101f50a7e2cd8c0282c714c40cf85d305d215fc0b1428584420dea04aca171a3e2312039c6df00e501e64468d33113501ce1b28cf105aa162403c403b807601cc04a424d922a0b3c3d2421b934e10544b340bd8f320b3c4854073800200ee43e870d0efe01cc01d8d05115e09f412d88c504f60932039c03b00a206f413d8996807700ec1388194807706541308051037a265c0cf8253089600ec4088073043620fc46f83c9076e02f41c2872d024d086e0de888d063a0c344e48b9c830f18dc4fb405180a2086c00a818705721fc210dc187116d01460288919030f061c60a80511a560a1410d40fb861603ea115c86d01ba21ba10dc87d030e305410d827b043d086e0c3821b00861c3c115889a84370a7c0c38051182a086c31f429f802a086c446428f832e087a142cc15030d010e0218666830f01440c386588457115c10f418780a216ec04fc0150649014604f8c15116e027c60a887d030e027c60a805104560b5c13f88c5188e226c2d18455049b0a142de422b982a22ba0c3c09f182a061c12d827c830f027c60a887d051a0144115809f182a093414788ab0b26061a147c5b50b96172446084cd029e228c13f88a8849b096c126428d88be087a115c24d013e30541158c010df908ae2c986b50c5a08aa126c24d00a2027c60a88af08be0a266e78996813f093404f819484c71efc4008cb711290936131824c850b1a9c2ed8dbc84fb32e43bf426380a2098c00a827b88be22ba131c263002a09c63bf82d104a62042131c015043e21f2126c015116d087e18486a30b7a15b46da414f915e223420a887c80a3014409bc19f0ca1037618580dc80a3014409b8bc3032905163e281098f7a04246cf83e308a21efc15b884a826f000402887c50f7a042422e83e6821305143dd4051849a04240cf846f11be20fc1e483b7017a049c39287230606094c00a8593102221f43bf80511145042600a825304c61dd409b814f043e0f9c2d281090f01087e0a7821f198d098e00a888d043621f212cc6050d3a21d205ec0bd07c9093604f824b84c2065201cc4c7007106ee26881ba848f005433c418b89a2062a014c3f7005106ee14281ba847f330424b407980f2058e16982be80c7058c03142358b320eb2119cd8510f508be2d18d4a845721f467688bc8453106c0228720844726ac20a896a843f339c09b40dd88ba037205cc1470f261cfc0a3879301d6064c237841d007a02e40ac421b88ba0c1c07d42198132322c37d4151801a0e040a8420980fe1cc201ec0e70079081e4d784c283db17240f641f59a5607ce37e8bd483db115c4c741d183d6362207dc59301f61a842de856d1b8103ee32380fa839b117469241c98b46168444a41c589462f7c0fa417988be05e20d4c19919c5062e1408d9682fb0fcc23285b7020e129a047c11d011d05e622b8980829f117409b4145856e211a09bc7ff05a21dba084c2d10ff903fe22f836680ef01dc65d40fd825204940b6810a81f726642ec40e5802a03563f484510fd5027e0008095802a1962048c2af02222f3a046c403085502262668c3880eb0d7c0524067802a2fda032c279002a0b2c62d842480b3295c03a8a84807316a40f0891f196d00ae2b78850802b16740008039002a17ac13c802b186616d40f78ca5179e305406580db038a073408480950856196c0868bc317a61b9c0888c1f0466)))) (q (q (ReplayFast.packedGroup 6 0x2c2dd801d01fe016401881890c82168c01740318b6a07bc018805b00e2104c039803d022a18d415440738b362e1418c407181d630bc094863508fd00c60758031011e0564617811316f1016e0758c63083a16344528bff04d901660a38162803b002c0e480ff0b7a1a8433780e701d609b45c78bfe8017002c2f5800b0002002c5e78c15038e016c034859d002a048c00e81bd00b101a600a81d680b3039418f89950475007600e8685001500760058001003a14e4299805880b7038401f82770b3a091c068866280b3002c00a8c15037a2f4c5e780f1043635fc05e824d0eb6105415c88fe803b3114005c01d026e00746bb807100b201f400e825b00d2016c2dd800b103a11d403d853900e501ee2dd8475103a0c541f08b3b16c224ac1e6822a80e7275c2e9400b832232a42cd8c3b1ade03ac03d807f0472062c2b7800b107a2ba418c81e916560a8c3484069803a35dc03e85bb00e6020c034805081070164039881d00fa16ec13884751a86083c06c407380e227ac02840719066007202dc05b00b2007416b81c480b7016c2dd894900fa11d40398ae500b2007412d816f0b7a1a9c33d807111721f2c0ff8211112d01ce2dd805b08ea252402c807d04e2350c107838880e305bc40e85bd0d4e176c00e8555117a14fc60088c080b712942cd801d00b630346b7405b96b2007412d80510a72148c462816f0a7205e42de86a10d4e19bc2ed85550ab214f41e488bd0e2a14fc18188c1073a087439a86db0106002a02cc2530039014e2da846f00521eb46b681f110e1007600e8374805f16f435486690d4e176c35085bb046636c42eb82e31b7a219a00ec257003a07bc3db801d0b6a07bc081807d005e014c0c98cab0caa016413a865b10062e5c179888680b3014c0178655062a01640e5805b0411016600e802f00a632ac2da81ef020601f432d84fb10060f0c36a870480a700bc00e81ef0b6a095402986d5011206ea029c17502ca0422017c01d0b6a07bc081807d0b7600bc0298539010a32c402c806988ea08d45bd40598b6a148463180f30e72127a029c02f003a01f411485b503de040c29087d101d6318c31b8053047e085a029c59b0dba1c04124402f803a16d40f7810309c201f411285bb052603fc029853900b211d411a802f196201a2017cb0b03fa085c572805b034a03e40f38a910c1a1824017406983de16d403e81cb0dba196c401827f183d01664f58053803a05940cc401d86ea01cc00e810708d2012402981931956015624c855709360292029c073003a110c25280c9012601542d0805917ae1a84337805280b30734403405581921ddc442845d0b2d00761ba825700e6007402a86410caa037202ac073003a32ac0c9813b00fa08940fe8655032e01a429c8085190609d40aa80df012601640388a0f189a1a3c097805480b3064c13a81fd195604ec59d8059189a082c34786d500a901a6039801d0caa065c0e482231a6e1a84337871510ea0f8c442401d839201cc03e801d0c82115c2de86a10c8e01a403b8323013a18fc1858bf0813b11bc01488be80ef218c15c87c680d30144022c1bd049500760e4807300fa08940fe801d06ee14e4022806900de059c413839908de0c0c1e486eb08ae2a142de80770be1011600e81c9008a065c69b86a10cde014c049c30b1119014e38a87771b35011602981cb0089014e03e807308de00a449a861503d6070c40b821700560c0c02986c51181014e4608cef0cde1a2c44b899b0aa900ae20b89410839007603980510386072c084846f00560074049809d17020cdc1f28052805701440de81c900e61654237856f005624d420b80e306061a3c17a84df0ce618b435385bd19e207b469586b480e716ec0d881fd00e603bc5e2807d044a027c1bb80851b722dec4eb89cd00e201dc4e3409f80e603bc5e28db9013e16f40a0c6a119ce2232077c5bb036219fc0a2814100e612942db82551a5a029467d80c91a5603ba0a2c073094a36e20a0c073094a01440de8db9013e0542098cbd908ca05f40b8892880e701cc1ba40e782620142039c25700e6054c40e81c90b7a1a8435385db029e14e4042814501ce063c62b40e78d4e176c350866f028101ce0a9881d039207d40a985bb01ce11d4039881d00fa12841d88b6882a7054c12b859b039203fc2de86a10d4e19bc0ed867b0bb6048c46084c9196a33bc0de830306aa0c24460825910f1092e2de86a10cde31f45908874836b032443041538b362dec0a9404580b60112098c1bd026101f60da8c7300f908ee48382b90fcd03960d182b901c907ce5f282ae83af168c48782b90fd5037606e863e80fb01f40da825b06e906d603e85bb0a2d065600d800d03ad03be2cb888c80fb095c03e409f8b42027a03ec07d020e16ec28681ef1ab901f612b85bb01de065429c89eb00fa00540cb81f30326320c06f8275010a14342da81ef0cb61b540da827b096201520f9c9eb042a02141bb81fd044a11d45bd89cb00ee2712077c195002a03bc2da81ef03e619540cb8d370d4219bc36a822319de095404488c083e707cc114c01501fe34dc350822b14ba2232111c309045507ce077801501fe07bc2da819501d61f4403d81f30446022411f8d3717b61a8411d82430cde08a41818cef118108fe0f787d10b3616d4081805b04fe1d8c0f4422381d6) (q (ReplayFast.packedGroup 6 0x1f6485878910b901ee3e987890fa901e6005826880ef1e24486407590021e243ff407381ee0f82038c30b0f12137c28e897880d3002c6e7405d80ba194202ac30b00a901760058bcd022a01a41738bbd00b901a600584ce80bb16c42cc82ad05510166689800b0a21014e5ce80cf098e0092018c309029233b2006c0030ea5002e006800310ee002a00dc3ed089e0bfa006c01b001a00c4022cbcd0b6209fc16b8c170ca100c64598015000635dc130803111321bfc45d402f861600ba018c475129214344b6894f12ca00c4022402f898e3692006c02f1a520032028c003118d00be017830b00360054446404380861e9a022c94908ea256c4a7896506460f441c48b4f17162d82017c0451782014c00d8045005e005402c8d5b00a101662cc80151a621dea029c04500b2356c5e0801500a6229c37f898080a7165402986b50c921a5433984d90aee069a02cc01b00b200544b7895d110a1c5402dc3d10ef101666ad80458036005400188c3111601144564055815215cc2ba822d09b9014e2b9857510ca069a018c323036e2d3a017c01b005e00c2021c689016900c6018801b0086356c5e0801500a3223402886ff008a2602028c015114e01161e88ce919c9010e6ad801511122f0444b844f1446192c3398715117100f662b8ce48063006c001851f062a0f840cd80310a1a2cda018c003003607bc01887b708e900c61f083151a8a2e4c28f894903362cca017c30b061224ba012c309124d00762388b9280372164006c0030017005446340098a6230fc1b280748007002c0018009001a006c0ea8c150ded0026001800900d6302a004c00b00060054004800d003607646558051198620e2004c015004a000c376809b197a1f4400486a1005e115400e402f997a026c2de85a3003b05f437540098016051c0da4003800600040048137000500260048db9001600bc00e827d051100be01780090af100be0018d770012000c459816f0b7a1a8432380788013002c017800902f100be005801d001209f4457889b06fe265c37e81bd053e014200eccad0007000c005801d0057345c014c0151ae900762dd81b10016000c0048029028e04cc00e4029800600a408384691a8a01240c980548053000c0058009004b36e40058d99003b03ec44640098012129462f89ce80132f1438385b70086014435281308007000c004806917a600740d18015001616f435080250fad007600180150012007415c80d4803b002c001801517a60ae43aa801c804b00940df899719ce0402012cce710350076418899680131c1c001c003032e050469b40038006285c00e4003800619042d18025003a002c2dd851708ae0024029809d064601da004c5bd0d4e176c0a385bb031200f43dc89968007002c012801d0b7600c4237887103d60024286802f003a11bc43881ab035e06f401483330b7614340058025028e265c0158303000500ae01582268007007426f866f0d16000c460848708ae197444a402f842e0174136400988de21c40f58281003e166c02987ad005e32940828173001201140d5821300b204a40ce805b17550166237810d098501163ae81eb050216d40e8821904d900c6038802501fe07242de86a70bb619ec350866f0016051c2ca804500b206f40d485bb0a1a00c4263871506460c0c2738c6f18a6077408e821680e3009400e85b503de040c01780ff0016051c2ca80c90d2a2f542ed85a3008900be2cd83f5005e2e143ae86da805f166c1fa8d2104fe07a2012c01d001616ec0758295005e0e4407f807103a619042d180730f720c7c2ef802500ee144c199832315c501ce1c880ff0c820ae42d185bd0d5219a43508657072216ec0c4853501d601cc1818c6318a60fac40c87c080e71ecc6cd4071803a00bc1c880ff00160a4c0fe8071039216f4350866f00f601cc07f81c90b7a1a9c33d886310ba0aec2638323045e186c273824f0c16079203dc39101fe07242de86a90cd21a7c32786a100f60e4407f80eb0606318c62983eb0cae14d403f807d0b9611ec67a848f100101f6448807d114d01fe447889d00fb0ec45e8407b8b7a1a84337871519aa366a038c0eb052a16d40f785070a4202cc08184d101e500be0178374807b0ae468f87ca805f0074005807101fe002c01781c90b7a1a84337803d00e7265c63e8cd480b331f4018403d805e07242de869f0c9e1a9c2ed800b003a01c4075803d0606318c62983eb00b100be005801d00e216d401781bd0d4a265c402880d1b42368c1e8808a80e303ac23781931482116c438841d0b1201740ac838b01ea0884608405b8e360a7202cc04507622f440184045912e309c2ac403d803a002c0de802f039216f435086a70cde176c38a8031914e347c45c402f81d60a542da802f03de0c4c08186c70cb618540e880f4803b002c00e803117a6039402881bd0236265a018c01d0016065c1158d99043d0076005801d08de00c400a870f01e20a1c20e4031803a002c0188051006211bc0c38417083a31bc2c683f70db606ac4154031832603ac4ba845a803b1c1c00e80ff00620724022800b00a2166c394403181fe002c2da8031037a074c352850706da02e44cb40318b36002c2dd8051007a1904119803106121b14635880a807b03ac28381ef042e023c09e40318b7606241468232805f07bc2da805a803b) (ReplayFast.packedGroup 6 0x50c01681c08067289405d81fd144a301c537808f056e00d402f809100662b440ac8a8902861df200dc003038e073c3778b830d81001e0038001003500960dc80748037001c00181fd007d001e04782b310d6006c04781fd000e144c0048bc100ba11cc45788bd113602144464007977a001a00dc08f056e006c5de88c6803707f400181f9011e0acc43581fd009a14dc0e98a190176017c019801b180e14d404782b70086314c3938091012a26f4458808b1012009408b8a948123286404782e702260152026c08f056e0acc0fe809104b6074c2f9804d1b1626f204ac1fd03c2074c56f8a6f15121cac568409190d2218c37781e110ba04d468440679746019c615408f83fa000c0478001007d023e001885680bb11c400440438086002402e82b7118d01760fe804300120172021c0890006112c0038bc108e211cc02188ef0006023c04888e311ce01f44684091891e2124429825d1099023e0018bbd1096123c424884f081a2132021c00708e611c45e0844b011207f40478bbd0086224c43f830b07de1024325867304b6098a021cbbd115e16ac24783f10122025445881e10646010c5e88bb706a6194c183867b10e613a427385350a7a13142658525118102562d5830b176e024e19188bc8123220c4428da70d5e2f42047c00708e622bc2388bc108960224047848f01221a4c4444091800e2f042388473115e023c04488c5091e097445b408f912e224c03e887e800f07f400388c680bb001c02e4089800623ac451808f0fda0004044408f802a228a044c2b31225019604988b68087123c5b883f10b4e0c8c2298428807311cc004403180ca01fa004c00118ba226c2e380090002142c3e780090002022c5e68857116e0c8c01c825b10210026000808b18ba226c191808f177e160c2c287c9116e022445783d108a600c4021887d118200241d884a1169a2eb45af4089916e317444d808b01121bfc446408f8002231200cc01915d1023614d81fb15f902260448bbf0b0a105c2e3819f02ad02265df858508da31745e6876502f60222045c0010f9222f2044c19f0f92171c62e8bcd098217f4501408587da22dc6d38645034d019e0338c988033007c00c887117f1020e00181f6800f001c1ba407f80060252030c061050501ee1dc891080f328c41018aee80ef00d45d1403f80ee30ac5d18c51007e1d5a03bc1b903ee2e8c03acd1100b101c603881b3029501c63e481f880db1a3c292406987f61b8a032c0030075001e00180070f89017600188fa80a70e1c5c48a3907c218dc18a8ae919fa31b2006c0e900a6003202cc27902d100ae0158be2804f009c01689f080ab2a9c54c405386960d0c58e405188ee1282026c7cd116a203a022c473199e171c2d68510806f0134255402b9b8e108a014c09704dd0036515833f1459002e1dc854e800719fc0058015005200340158505000500ae006800b0056038407680370e86008c0468c1517a6167409f823d0ba500de0058015005209a2015cbcf00150036005802b00520054001c0030fe2003415c89188057002c0158015179e016460a402b801616c400a8bcf00ea3052014c0010015006e05d80368027172c280400d800626ea005c8b70007000c00d800c80070114001800b17a62f3c07080ed0e86008c0468c1504ee00ac028400b800616d4009804504ee002c0298bcf00523294155810d022224042614053800209a2001c045000631cc03c400380ba06f402a804517a6006c2ce800b000601a4078806d04d209cc029853500c9014e050805280db31ac13440658d623364289883680a332644154013808a004c60a81bd179e006c02a827700062f4c3a1802b138235fc49282cf0f6100ae269806c80270114015800b00ba004c0de801b00aa000c0228bd3014201dc2ca8d7f00a2314436880db035606b4399812b00e1014600d804517a6000c005805500ba2f0c00981bd0142314436880db0356210c3fc806500a215cc13989250f6208c469f894680ef01145e9804504ee01dc5e78c15039e071c03c80e1011a20ac11e8c4480f3011403b8c15039e06f45e7801b00aa002c00180e101e2270c2f282370482056c0f189ed19f20482036c72f00d901de02a807880e309cc0a64069979e011202ecc1500890156000804480a3165406786b50aee131c32489650272102a022c051003701142f5801a808b006c0058195008a01545d2826680ab002c02288e9003721dc2d8800b00362f3c60a805900ba2efc60a8001037a2f4c225846b00e201dc2ca80690b9a0152038c70712b901a62cb8789059e1e6a02cc5b1177a2efc088805880bb16c45df805d003630543a18023179e03b407080db0e0e2f4c2d8800b089611ac0888059011a01a4038896f06c2102c32386650f5e255c2594071982a06f4383807100022f4c1e88595017a02bc6304069982a00040de87071246002c485806900f501d602c81110a22171202cc27703e5006e02c8075003616c45df844b17822ef444d830b1a66192c45e83230b4e080202cc8591119006e5e0885900ba016403f88ab110222446a4801b19ce230434585550a7a228203fc075111a231403ec45900d101d600587ce80d30c2c67483d10c6605dc1a8405d80ba16c45df82770b6200a4048405d80ba01a442c8bc10b622efc225807d0b2a01d416680551119))) (q (ReplayFast.packedGroup 6 0x13401f8055197e006c2f4402381360044036803f0046027400080c10726001c0138b4d006a014c6134035807600d461780970121009e01f806500ad005601f812c802301dc01180030136027400083350096010400883c9018212e40c680a70b0a226c01e8323003a21341858b2d069a00543198711006d007655b8299003a2c7a008c0410002026c001802300960cd40088065156e0234000809d013600b40018041000e008c025833500ba064c10a802680cb0c8c44d405d91f20f444ae88e1005e23b2020c09b013a000402080c1000e015e45783d11171010604d898b000202740018023009606340248041000e01fc66480a4804f000409280270bf101060c98001013a026c01e83ed11620c2c01183c909723154319835100ae04946dd8041155e2ce4213834c80970cd40b6810b0032019444d80931659008e000802302da012c20f844f009e027c01e40238002008c025841f089e00f4027818d014e012465f858500aa013602680a48097226c01f8079010a116401e40238136027400083c9018212e45fe80790326029c2c285830116262c44b8893011e105c02e830b0d1a008c29f80370096263a047c98b07920c0c1c780150d1a363429f898e8117027406080a70b0a2ff4227803d0036105a037c44f0079008e2e5898b1126023c403401180460cc4008405f80b6022c0008333004236ec07e4011989a025c00885f900be17e410a80b0808f152419c8345008e2d42022c06f0089025e05d8003012e016c05f8a8a80a7123c042401580a60052053cccf002900260048d70814300240d0409f9ab2005204ecba70029026e5c98014812b00241c140918012346a047c0091a55022e5e6801480b7317400a403388d60052016c5c70029007600482de802711c400a4007800e00f400a8039003a11c4036803f0002004c44d88bd005a0c8c02d8084800f001c00087cf002a2cd400380330002022c46288bd06161de438a408b802a0024003800100ee142c2e38257089600cc44d8d9906160fb44ea87708113000c00088568107005400485ad00023504041404f88a60212023c04f008d004e009877e80cf028c04c83b700cd021600088ae80db00fc0db879c8027002400a8013003a020a02dc453168d004e45b8009117a21ac009817f030222bc004801508e212f443b803f0106320410a81268027002400a84c7010a231401f889b0b4e21ac2388013115e21dc42b8ccf0b0a160c19184170ed60c0c00c84d90cda19dc330862b09ce139414b853d0a7e21144608811043a14cc0364013801200542ca803f113621ac238805b0606105c009803a80b7131c04288c500b61362042c015001211c45d3808280ff21d41e688b880fb2d2400a407988ce005202ec0150002119c43f403d80022232004c009000222da004c00904c200e600080070f9d002600a8001007222bc03c8009000201744464009802a0f44004844b061600f203cc001118901de5e0801480cf17dc03b405d80ba0052012c9f9053228aa000c27905160004001802500cd01ae5df8014809b01ac0264077807600da03ac3eb006d01c645783d11189006e1c7801a807f118c6db803e80df05ac5be406980d2278c1a58a7c80d30cfc1a189e680c30184564834b1409018619f834314110136037804c808b011425d4031819a2df200ac031002a00fa02cc03b0831004e229801280ab11dc255404d89160222025c3650111011624a8088805b1cfc0164025802a0092021c243003500c600380310ff100fe01888c680770fd40444031800600c201bc485011100d63a38088806722dc00a87f08037006c2e9403180fe000401d88b6805b1a042c68471178a064c63b8207006d00a60c980279b76010200dcc2d0b3a00c445b4017803622ba003c007002e07f400181b2800f023c15b88c7000e005c0fe800300ba11c40384007800e2314014808f056e231c446800908e6009c45b4029811e0acc435401b87a21fea00bc017000e07f428b800703fa005c00d84711af9006e003801b011e0acc491801b011e0acc485801b000e07f4022808f0566245400d808f056601f448c402780fa22ba00dc01b0002001c4628001001211cc457805d116e01f4446401b802e001c0fe8516802f001c047801b052e00a40168017041e01e200bc0070036023c014802d0536078410182b703fa000c134893b0582005c31a826b0562029c05b80c3138e28044f48027019604443b28009137a16cc3b9800100d2010a013c01b0406285404782b313e2009c0a180331416057406340338036080c5298a15011e0a6c50081df00960acc0018c8901a610d409480d71a5e10e40b0818300c100b60fe8be1143100a6047801b053607fc00382b703fa00a450c8a970226043c05d86d9159e0a4408b8009005a301c5438a6d048a050c393877c805b2a1c5678bef14da050c0ac877c8053090400d8203041e271c2e9401b805a015c10289d1143e00b402b81fd040a074c000800703fa000c01482df005a015c10281fd000e09a411b808f056e0acc001801b00b221a200dc02d00ae023c02a81fd000e00a413488e9040a0acc00d886a805b023c159802d10d62894019810f18a100ce0168a25011e07f40018055037201da016c001144a023c15981fd180e29bc0198009022e047c08e8a9f15a22a240af80c50156) (q (ReplayFast.packedGroup 4 0xecc1f08887000a0f841d980990a62149439a807309aa0202006c0150022003c050800d013602740038017003231a41af8046802f003c04e8001002d00661818cdf07290056007809d000201c400a8011001e003404e817f000e12e41d9803d010a12d433286470e2e01d42044015801a000403780771135003e00a802d00f2004400480a30036042c00f800f00420b2200ac001001a00a408c806b0b0e161400880a3013602740c9805f0bf212e41d980370062008a006c003001a01f42c28419082e046400c400d800600540088009003a003401f802d0002009402c812500a2083444d81850842254a012c0eb014100660088015024a028c03e8587003203ac011804516fa019a011c0110146025200ec0030002003404d803f00ca23d2006c09b00da00fc008839f0132000400e802307920d2c01280031136002400a804f00fa064c03d85850832105c3b580190232011400689f9148e01841288063015a01a40218086804b00b400e80230696026c03680110526002400a8959041a0092011c01d005a026c036803f002202740008007097202241498009002a256410681fb004a0d2444d802b009e0a641e986371551007604d806d0022028c0008003002a007442b401b842a0492008c09d0006004400a8023031a029c0248585082e) (ReplayFast.packedGroup 2 0x50006112c00088b7002600cc446802f1135001604180011179000e01c800300b6001410a802c800b00240038005013a002c6478a8a8017001409384bc8013000404e83c9000a130c03840058006004404d809d002a0c0c002854900160a8400b8006800b00541818011001e0284004809d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20972 : (runProg 6 (evenMask 217) (s20972,get4 s20972 0) p20972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h36 h46 h52 h54 h63 h64 h76 h87 h88 h93 h94 h100 h110 h114 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20972 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5199 u26 26),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R Z6762 u52 52),Z973,Z973⟩,(R u121 Z2126 121),Z3458⟩,⟨⟨Z291,(R Z5375 u26 26),Z291,Z291⟩,⟨(R u121 Z1276 121),Z7023,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2334,Z3805⟩,⟨⟨(R Z518 u12 12),Z5608,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1706,(R Z7616 u52 52),Z1706,Z1706⟩,Z2664,Z4350⟩,⟨⟨Z774,(R (R Z5801 u63 63) u127 127),Z774,Z774⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2953 121),Z4955⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1067 93),Z6814,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2194,Z3585⟩,⟨⟨(R u71 Z329 71),(R Z5395 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1379,Z7258,Z1379,Z1379⟩,(R Z2448 u127 127),Z3859⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5650,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1765,Z7779,Z1765,Z1765⟩,Z2761,Z4578⟩,⟨⟨Z808,(R Z5841 u114 114),Z808,Z808⟩,(R u7 Z1981 7),(R u57 Z3020 57),Z5027⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5309 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1115 88),Z6865,(R u88 Z1115 88),(R u88 Z1115 88)⟩,Z2237,Z3675⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5414 u26 26) u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R Z7288 u52 52),(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,(R Z2505 u128 128),Z4082⟩,⟨⟨Z660,Z5748,Z660,Z660⟩,⟨(R u36 Z1825 36),Z7818,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2852,(R Z4682 u114 114)⟩,⟨⟨(R Z885 u26 26),(R (R Z5871 u63 63) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u71 Z2021 71),(R (R Z3119 u92 92) u128 128),(R Z5080 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5345 u26 26),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1226 88),Z6911,(R u88 Z1226 88),(R u88 Z1226 88)⟩,Z2269,Z3756⟩,⟨⟨(R u76 Z469 76),Z5474,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1606,Z7539,Z1606,Z1606⟩,Z2613,Z4214⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,(R Z7844 u52 52),Z1902,Z1902⟩,Z2916,Z4927⟩,⟨⟨Z926,Z6723,Z926,Z926⟩,(R Z2077 u100 100),Z3353,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5203 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,Z6774,Z1000,Z1000⟩,(R Z2157 u46 46),Z3489⟩,⟨⟨Z295,(R Z5379 u26 26),Z295,Z295⟩,⟨Z1322,(R Z7105 u52 52),Z1322,Z1322⟩,(R (R Z2345 u110 110) u125 125),Z3826⟩,⟨⟨Z535,Z5615,Z535,Z535⟩,⟨(R u36 Z1724 36),(R Z7625 u52 52),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2701,Z4434⟩,⟨⟨Z788,Z5809,Z788,Z788⟩,Z1953,(R u121 Z2961 121),Z4981⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5271 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z6827 u52 52),Z1082,Z1082⟩,Z2210,Z3616⟩,⟨⟨(R u7 Z335 7),(R Z5399 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1388 u92 92),Z7265,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2452 u127 127),Z3863⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5713,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1803,(R Z7792 u52 52),Z1803,Z1803⟩,(R Z2769 u125 125),(R Z4598 u114 114)⟩,⟨⟨(R u65 Z840 65),Z5848,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1990 7),(R u57 Z3033 57),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5317 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),Z6869,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2241,Z3710⟩,⟨⟨(R u1 Z398 1),(R (R Z5442 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7378,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u57 Z2512 57),Z4110⟩,⟨⟨(R Z677 u46 46),Z5754,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1833 36),Z7824,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2873 u87 87) u127 127),Z4698⟩,⟨⟨Z901,Z6071,Z901,Z901⟩,Z2030,(R u62 (R u57 Z3129 57) 62),(R Z5084 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5350 u26 26),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 (R Z1230 u87 87) 88),Z6941,(R u88 (R Z1230 u87 87) 88),(R u88 (R Z1230 u87 87) 88)⟩,(R u76 Z2275 76),Z3762⟩,⟨⟨(R u76 Z478 76),(R (R Z5480 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7598,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2638 u52 52),(R Z4274 u26 26)⟩,⟨⟨(R u7 Z723 7),Z5784,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1909,(R Z7849 u52 52),Z1909,Z1909⟩,(R Z2925 u128 128),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z943,(R Z6729 u52 52),Z943,Z943⟩,(R Z2082 u100 100),Z3382,(R (R Z5156 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5207 u26 26) u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1009 88),Z6786,(R u88 Z1009 88),(R u88 Z1009 88)⟩,(R Z2162 u46 46),Z3503⟩,⟨⟨(R u7 Z317 7),(R Z5383 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z7168 u52 52),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2426 u63 63),Z3830⟩,⟨⟨(R u76 Z576 76),Z5630,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1743,(R Z7665 u52 52),Z1743,Z1743⟩,(R (R Z2715 u100 100) u114 114),Z4458⟩,⟨⟨(R u76 Z796 76),(R (R Z5815 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1963,Z2965,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5279 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z6854 u52 52),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,Z2220,Z3644⟩,⟨⟨(R u7 Z341 7),(R (R Z5403 u26 26) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1392 u92 92),Z7269,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2475 u46 46) u64 64),Z3874⟩,⟨⟨(R u93 Z631 93),Z5718,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1814 u100 100),(R Z7806 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2806 126),Z4642⟩,⟨⟨(R u65 Z849 65),(R (R Z5852 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),(R u121 Z3048 121),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5323 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),Z6875,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2245,Z3719⟩,⟨⟨(R u65 Z422 65),Z5464,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1520 62),(R Z7421 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2548 121),Z4154⟩,⟨⟨(R Z699 u94 94),(R (R Z5760 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7829,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R Z2877 u87 87) u127 127),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z911,(R Z6442 u52 52),Z911,Z911⟩,(R u36 Z2047 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5366 u26 26),Z247,Z247⟩,⟨Z1235,Z6974,Z1235,Z1235⟩,(R u76 Z2284 76),Z3778⟩,⟨⟨(R u76 Z482 76),(R Z5494 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1692 65),Z7605,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2651,(R (R (R Z4309 u26 26) u63 63) u127 127)⟩,⟨⟨(R u71 Z740 71),(R (R Z5788 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1921,(R u57 Z2940 57),(R Z4944 u26 26)⟩,⟨⟨Z958,(R Z6746 u52 52),Z958,Z958⟩,(R u57 Z2095 57),Z3413,(R (R (R Z5182 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z6804 u52 52),Z1023,Z1023⟩,(R Z2185 u110 110),Z3534⟩,⟨⟨(R u71 Z322 71),(R Z5388 u26 26),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1347 28),Z7220,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2432,Z3837⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7687 u52 52),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2719,Z4554⟩,⟨⟨Z800,(R (R Z5834 u63 63) u127 127),Z800,Z800⟩,(R Z1974 u110 110),(R u126 (R u121 Z2992 121) 126),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5299 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1105 88),Z6859,(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2224,Z3663⟩,⟨⟨(R u71 Z364 71),(R Z5409 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1412 28),Z7275,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2489,Z3878⟩,⟨⟨Z647,(R Z5738 u114 114),Z647,Z647⟩,⟨(R u36 Z1819 36),Z7812,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 Z2818 126),Z4662⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),(R Z3069 u127 127),(R Z5075 u26 26)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5341 u26 26),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1222 88),(R Z6881 u52 52),(R u88 Z1222 88),(R u88 Z1222 88)⟩,(R u36 Z2253 36),Z3737⟩,⟨⟨(R u65 Z431 65),Z5469,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),(R Z7484 u52 52),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2581 u52 52) u54 54),Z4178⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5771,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1894,(R Z7835 u52 52),Z1894,Z1894⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z4908⟩,⟨⟨(R Z915 u114 114),(R Z6695 u52 52),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2070,Z3331,Z5138⟩⟩,⟨⟨⟨Z286,(R Z5370 u26 26),Z286,Z286⟩,⟨(R u121 (R u93 Z1268 93) 121),Z7011,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2310,Z3784⟩,⟨⟨Z491,(R (R Z5507 u63 63) u127 127),Z491,Z491⟩,⟨(R u65 Z1700 65),(R Z7610 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2660,Z4330⟩,⟨⟨(R u71 Z748 71),(R (R Z5795 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1925,(R u57 Z2948 57),(R Z4948 u26 26)⟩,⟨⟨(R Z968 u87 87),Z6757,(R Z968 u87 87),(R Z968 u87 87)⟩,(R u121 Z2119 121),Z3427,(R (R Z5192 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5200 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z6764,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨Z292,(R (R Z5376 u26 26) u114 114),Z292,Z292⟩,⟨(R u121 Z1277 121),(R Z7029 u52 52),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2339,Z3806⟩,⟨⟨(R u76 Z522 76),(R Z5611 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1712,(R Z7621 u52 52),Z1712,Z1712⟩,Z2665,Z4358⟩,⟨⟨(R Z779 u12 12),(R Z5803 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2955 121),Z4956⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5246 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u87 87),Z6815,(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2196,Z3586⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5396 u26 26) u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,Z7261,Z1381,Z1381⟩,Z2449,Z3860⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5651 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u36 Z1773 36),(R Z7780 u52 52),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2764,Z4582⟩,⟨⟨Z811,Z5843,Z811,Z811⟩,(R u7 Z1984 7),(R u57 Z3021 57),Z5040⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5312 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1118 88),Z6866,(R u88 Z1118 88),(R u88 Z1118 88)⟩,Z2238,Z3677⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z5415 u26 26),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u93 Z1487 93),(R Z7292 u52 52),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2506 u110 110) u128 128),Z4086⟩,⟨⟨Z663,(R (R Z5749 u63 63) u127 127),Z663,Z663⟩,⟨(R u36 Z1827 36),Z7820,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2854,(R Z4686 u114 114)⟩,⟨⟨Z891,(R (R Z5872 u63 63) u127 127),Z891,Z891⟩,(R u71 Z2022 71),(R (R Z3120 u92 92) u128 128),(R Z5081 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5347 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1227 88),Z6912,(R u88 Z1227 88),(R u88 Z1227 88)⟩,Z2271,Z3758⟩,⟨⟨(R u76 Z470 76),(R Z5475 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1618 28),(R Z7550 u52 52),(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2632,Z4242⟩,⟨⟨(R u7 Z716 7),Z5779,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1903,(R Z7846 u52 52),Z1903,Z1903⟩,(R u88 Z2917 88),(R Z4931 u114 114)⟩,⟨⟨Z935,Z6724,Z935,Z935⟩,(R Z2078 u100 100),Z3355,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5204 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1002 88),(R Z6777 u52 52),(R u88 Z1002 88),(R u88 Z1002 88)⟩,(R Z2159 u46 46),Z3498⟩,⟨⟨Z296,(R Z5380 u26 26),Z296,Z296⟩,⟨(R (R Z1336 u92 92) u94 94),Z7145,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2346 u110 110) u125 125),Z3827⟩,⟨⟨Z545,(R (R Z5616 u63 63) u127 127),Z545,Z545⟩,⟨(R u36 Z1726 36),(R Z7628 u52 52),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2710,Z4442⟩,⟨⟨(R u76 Z790 76),(R (R Z5810 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1957,(R u121 Z2962 121),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5273,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1084,Z6849,Z1084,Z1084⟩,Z2212,Z3619⟩,⟨⟨(R u7 Z336 7),(R Z5400 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1389 u92 92),Z7266,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2453 u127 127),Z3866⟩,⟨⟨Z599,Z5714,Z599,Z599⟩,⟨Z1805,Z7798,Z1805,Z1805⟩,(R Z2770 u125 125),Z4602⟩,⟨⟨(R u65 Z843 65),(R (R Z5849 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1992 7),(R u57 Z3034 57),Z5052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5318 u26 26),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z6871,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2242,Z3712⟩,⟨⟨(R u65 Z415 65),Z5454,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7381 u52 52),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u57 Z2518 57),(R Z4126 u26 26)⟩,⟨⟨Z679,(R Z5755 u114 114),Z679,Z679⟩,⟨(R u36 Z1836 36),(R Z7825 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2874 u87 87),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z902,Z6086,Z902,Z902⟩,(R u36 Z2041 36),(R u62 (R u57 Z3130 57) 62),(R Z5085 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5351 u26 26) u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 (R Z1231 u87 87) 88),(R Z6944 u52 52),(R u88 (R Z1231 u87 87) 88),(R u88 (R Z1231 u87 87) 88)⟩,(R u76 Z2278 76),Z3763⟩,⟨⟨(R u76 Z479 76),(R (R Z5487 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1659,Z7601,Z1659,Z1659⟩,Z2640,(R Z4280 u26 26)⟩,⟨⟨(R u71 Z733 71),(R (R Z5785 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1914,(R Z7851 u52 52),Z1914,Z1914⟩,(R u57 Z2933 57),(R Z4939 u26 26)⟩,⟨⟨Z945,Z6740,Z945,Z945⟩,Z2083,Z3384,(R (R Z5164 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5212,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1012,Z6788,Z1012,Z1012⟩,Z2164,Z3505⟩,⟨⟨(R u71 Z318 71),(R (R Z5384 u26 26) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1341,(R Z7200 u52 52),Z1341,Z1341⟩,Z2428,Z3831⟩,⟨⟨(R u76 Z577 76),(R (R Z5631 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1756,(R Z7671 u52 52),Z1756,Z1756⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u76 Z797 76),(R (R Z5816 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1966,(R u62 (R u57 Z2966 57) 62),(R Z5015 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5288,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1101 u54 54),Z6856,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2221,Z3653⟩,⟨⟨(R u71 Z361 71),(R (R Z5404 u26 26) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1399 28),(R Z7270 u52 52),(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R (R Z2477 u46 46) u64 64),Z3875⟩,⟨⟨(R u93 Z635 93),(R (R Z5724 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1815 u100 100),Z7808,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 Z2807 126),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2007 71),(R u121 Z3058 121),(R Z5057 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5324 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1219 88),(R Z6876 u52 52),(R u88 Z1219 88),(R u88 Z1219 88)⟩,(R u36 Z2247 36),Z3721⟩,⟨⟨(R u65 Z424 65),Z5466,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,(R Z7466 u52 52),Z1553,Z1553⟩,(R u121 Z2550 121),Z4162⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5766,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1871,(R Z7830 u52 52),Z1871,Z1871⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z912 u114 114),(R Z6623 u52 52),(R Z912 u114 114),(R Z912 u114 114)⟩,Z2058,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z5117⟩⟩,⟨⟨⟨Z267,(R (R Z5367 u26 26) u114 114),Z267,Z267⟩,⟨(R u57 Z1250 57),Z6976,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u76 Z2287 76),Z3780⟩,⟨⟨Z484,(R Z5497 u114 114),Z484,Z484⟩,⟨(R u65 Z1694 65),Z7607,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2655,(R (R (R Z4310 u26 26) u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z5792,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1922,(R u57 Z2942 57),(R Z4945 u26 26)⟩,⟨⟨(R Z964 u87 87),Z6748,(R Z964 u87 87),(R Z964 u87 87)⟩,(R u121 Z2112 121),Z3417,Z5183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5237,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1054 93),Z6810,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2187 u110 110),Z3581⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5389 u26 26) u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1349 28),Z7223,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2434,Z3840⟩,⟨⟨(R u76 Z585 76),Z5645,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7774 u52 52),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2735,Z4562⟩,⟨⟨(R u76 Z801 76),(R (R Z5836 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1975 u110 110),(R u126 (R u121 Z2997 121) 126),Z5022⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5301 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1106 88),Z6860,(R u88 Z1106 88),(R u88 Z1106 88)⟩,Z2230,Z3665⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z5410 u26 26),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z7278,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,(R (R Z2501 u110 110) u128 128),Z3879⟩,⟨⟨Z652,(R (R (R Z5742 u63 63) u114 114) u127 127),Z652,Z652⟩,⟨(R u36 Z1820 36),(R Z7813 u52 52),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z2821 u114 114),Z4666⟩,⟨⟨Z859,(R (R (R Z5862 u63 63) u114 114) u127 127),Z859,Z859⟩,(R u71 Z2016 71),Z3071,(R Z5077 u26 26)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5342 u26 26),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u88 Z1223 88),(R Z6883 u52 52),(R u88 Z1223 88),(R u88 Z1223 88)⟩,Z2254,Z3738⟩,⟨⟨Z440,Z5470,Z440,Z440⟩,⟨Z1585,(R Z7488 u52 52),Z1585,Z1585⟩,(R (R Z2582 u52 52) u54 54),Z4182⟩,⟨⟨Z705,Z5772,Z705,Z705⟩,⟨Z1897,(R Z7838 u52 52),Z1897,Z1897⟩,(R u88 Z2908 88),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),Z6714,(R Z916 u114 114),(R Z916 u114 114)⟩,Z2071,Z3335,Z5139⟩⟩,⟨⟨⟨Z287,(R Z5371 u26 26),Z287,Z287⟩,⟨(R u121 Z1270 121),(R Z7014 u52 52),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2316 u46 46),Z3789⟩,⟨⟨Z493,(R (R Z5508 u63 63) u127 127),Z493,Z493⟩,⟨(R u65 Z1701 65),Z7613,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2661,Z4334⟩,⟨⟨(R u71 Z749 71),Z5798,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1928,(R u121 Z2949 121),(R Z4949 u26 26)⟩,⟨⟨(R Z969 u87 87),Z6759,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u121 Z2121 121),Z3428,(R Z5195 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5201 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z984 28),Z6772,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2131,Z3470⟩,⟨⟨Z293,(R Z5377 u26 26),Z293,Z293⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7032 u52 52),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2342 u110 110) u125 125),Z3808⟩,⟨⟨(R u76 Z525 76),Z5612,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1720,Z7623,Z1720,Z1720⟩,Z2697,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),(R Z5805 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z1950 u46 46) u54 54),(R u121 Z2956 121),Z4957⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5266,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z6816 u52 52),Z1076,Z1076⟩,Z2198,Z3609⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5397 u26 26) u114 114),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1384,Z7262,Z1384,Z1384⟩,(R Z2450 u127 127),Z3861⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5652 u63 63) u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1791,Z7787,Z1791,Z1791⟩,(R Z2766 u125 125),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z5845,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1986 7),(R u57 Z3022 57),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5314 u26 26),Z87,Z87⟩,⟨(R Z1127 u94 94),(R Z6867 u52 52),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2239,Z3707⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5416 u26 26) u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z7330 u52 52),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2507,(R Z4098 u114 114)⟩,⟨⟨(R Z675 u46 46),Z5750,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u36 Z1829 36),(R Z7821 u52 52),(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2857,(R (R (R Z4690 u63 63) u114 114) u127 127)⟩,⟨⟨Z892,Z6014,Z892,Z892⟩,(R u71 Z2023 71),(R Z3121 u92 92),(R (R Z5082 u26 26) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5348 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1228 88),(R Z6915 u52 52),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u76 Z2272 76),Z3759⟩,⟨⟨Z476,Z5477,Z476,Z476⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z7562 u52 52),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R Z2634 u52 52),Z4246⟩,⟨⟨(R u7 Z720 7),Z5781,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,Z7847,Z1905,Z1905⟩,(R u88 Z2920 88),Z4934⟩,⟨⟨Z938,Z6725,Z938,Z938⟩,(R Z2079 u100 100),Z3357,(R Z5151 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5205 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,Z6780,Z1006,Z1006⟩,Z2160,Z3500⟩,⟨⟨Z297,(R (R (R Z5381 u26 26) u63 63) u127 127),Z297,Z297⟩,⟨(R (R Z1337 u92 92) u94 94),Z7147,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2401,Z3828⟩,⟨⟨(R u76 Z573 76),Z5618,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1729,(R Z7630 u52 52),Z1729,Z1729⟩,(R (R Z2713 u100 100) u114 114),(R Z4446 u114 114)⟩,⟨⟨(R u76 Z791 76),Z5812,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1960,(R u121 Z2963 121),Z4988⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1093,Z6851,Z1093,Z1093⟩,Z2213,Z3620⟩,⟨⟨(R u7 Z338 7),(R Z5401 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1390 u92 92),Z7267,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2454,Z3868⟩,⟨⟨(R Z625 u29 29),Z5715,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1808,Z7799,Z1808,Z1808⟩,(R Z2771 u125 125),Z4610⟩,⟨⟨(R u65 Z845 65),Z5850,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1993 7),(R u121 Z3046 121),(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5321 u26 26) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z6872 u52 52),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2243,Z3713⟩,⟨⟨(R u65 Z418 65),(R Z5458 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1515 62),(R Z7393 u52 52),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u121 Z2544 121),Z4130⟩,⟨⟨Z680,Z5757,Z680,Z680⟩,⟨(R (R u36 Z1839 36) u52 52),Z7827,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R Z2875 u87 87) u127 127),Z4714⟩,⟨⟨Z904,(R Z6094 u52 52),Z904,Z904⟩,(R u36 Z2042 36),(R u62 Z3183 62),(R Z5086 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5363 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 (R Z1232 u87 87) 88),(R Z6957 u52 52),(R u88 (R Z1232 u87 87) 88),(R u88 (R Z1232 u87 87) 88)⟩,Z2280,Z3775⟩,⟨⟨(R u76 Z480 76),(R Z5488 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u1 Z1672 1),Z7602,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2647,(R Z4288 u26 26)⟩,⟨⟨(R u71 Z736 71),Z5786,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1919,(R Z7852 u52 52),Z1919,Z1919⟩,(R u57 Z2938 57),(R Z4941 u26 26)⟩,⟨⟨Z947,Z6741,Z947,Z947⟩,(R u57 Z2086 57),Z3385,(R (R Z5171 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5213,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1015 88),(R Z6791 u52 52),(R u88 Z1015 88),(R u88 Z1015 88)⟩,Z2177,Z3527⟩,⟨⟨(R u71 Z319 71),(R Z5385 u26 26),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1344 28),Z7207,(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2429,Z3833⟩,⟨⟨(R u76 Z579 76),(R (R Z5637 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7683 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2717 u100 100),Z4534⟩,⟨⟨Z798,(R (R Z5831 u63 63) u127 127),Z798,Z798⟩,(R Z1971 u110 110),(R u62 (R u57 Z2970 57) 62),Z5017⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5290,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z6857,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,Z2222,Z3656⟩,⟨⟨(R u71 Z362 71),(R (R Z5406 u26 26) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1401 28),Z7273,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2480 u46 46) u64 64),Z3876⟩,⟨⟨(R u93 Z641 93),Z5730,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1816 u100 100),Z7809,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 Z2812 126),(R Z4650 u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z5858 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2010 71),(R u121 Z3059 121),Z5060⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5325 u26 26),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1220 88),Z6878,(R u88 Z1220 88),(R u88 Z1220 88)⟩,Z2248,Z3733⟩,⟨⟨(R u65 Z427 65),(R Z5467 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u63 63),(R Z7472 u52 52),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u121 Z2551 121),(R Z4166 u114 114)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5767 u63 63) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1879,(R Z7832 u52 52),Z1879,Z1879⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z4904⟩,⟨⟨(R Z913 u114 114),(R Z6683 u52 52),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2059,Z3321,Z5118⟩⟩,⟨⟨⟨Z268,(R Z5368 u26 26),Z268,Z268⟩,⟨(R u57 Z1251 57),Z6977,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R Z2289 u100 100),Z3782⟩,⟨⟨Z485,(R (R Z5502 u63 63) u127 127),Z485,Z485⟩,⟨(R u65 Z1695 65),Z7608,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2656,(R (R (R Z4311 u26 26) u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),Z5793,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1923,(R u57 Z2943 57),(R (R Z4946 u26 26) u114 114)⟩,⟨⟨(R Z966 u87 87),Z6749,(R Z966 u87 87),(R Z966 u87 87)⟩,(R u121 Z2115 121),Z3422,(R (R Z5189 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5241 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,Z6811,Z1056,Z1056⟩,(R Z2188 u110 110),Z3582⟩,⟨⟨(R u71 Z326 71),(R Z5392 u26 26),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z7224,Z1358,Z1358⟩,Z2438,Z3854⟩,⟨⟨(R u76 Z587 76),Z5648,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1763 u114 114),Z7777,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2741 u54 54),(R Z4566 u114 114)⟩,⟨⟨(R u76 Z802 76),(R (R Z5837 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,(R Z1976 u110 110),(R u126 (R u121 Z2998 121) 126),(R Z5023 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1109,(R Z6861 u52 52),Z1109,Z1109⟩,Z2235,Z3666⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5411 u26 26) u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),Z7284,(R u28 (R (R Z1418 u12 12) u26 26) 28),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,(R (R Z2503 u110 110) u128 128),Z3881⟩,⟨⟨Z654,Z5743,Z654,Z654⟩,⟨(R u36 Z1822 36),(R Z7815 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2825,(R (R Z4670 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5868 u63 63) u127 127),Z864,Z864⟩,(R u71 Z2018 71),(R (R Z3092 u52 52) u64 64),(R Z5078 u26 26)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5343 u26 26),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u88 Z1224 88),Z6893,(R u88 Z1224 88),(R u88 Z1224 88)⟩,(R u36 Z2256 36),Z3739⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5471,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u93 Z1591 93),Z7493,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2585 u54 54),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5773 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,(R Z7840 u52 52),Z1899,Z1899⟩,(R u88 Z2911 88),(R Z4921 u26 26)⟩,⟨⟨Z917,Z6715,Z917,Z917⟩,Z2072,Z3337,Z5141⟩⟩,⟨⟨⟨Z288,(R (R (R Z5372 u26 26) u63 63) u127 127),Z288,Z288⟩,⟨(R u121 Z1271 121),Z7017,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2318 u46 46),Z3801⟩,⟨⟨(R Z514 u12 12),Z5606,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1703 65),Z7614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2662,Z4342⟩,⟨⟨(R u71 Z751 71),Z5799,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1931,(R u121 Z2951 121),(R Z4950 u26 26)⟩,⟨⟨Z970,Z6760,Z970,Z970⟩,(R u121 Z2123 121),Z3443,(R Z5197 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5202 u26 26) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z997 88),Z6773,(R u88 Z997 88),(R u88 Z997 88)⟩,Z2145,Z3471⟩,⟨⟨Z294,(R Z5378 u26 26),Z294,Z294⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7093 u52 52),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2344 u110 110) u125 125),Z3823⟩,⟨⟨(R u76 Z529 76),Z5613,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u36 Z1723 36),Z7624,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2699,Z4430⟩,⟨⟨(R u76 Z785 76),Z5807,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1951,(R u121 Z2957 121),Z4980⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5268,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,Z6825,Z1081,Z1081⟩,Z2207,Z3615⟩,⟨⟨Z334,(R Z5398 u26 26),Z334,Z334⟩,⟨Z1386,(R Z7263 u52 52),Z1386,Z1386⟩,(R Z2451 u127 127),Z3862⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5712,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1802,Z7791,Z1802,Z1802⟩,(R Z2767 u125 125),Z4594⟩,⟨⟨(R u1 Z823 1),(R (R Z5846 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),(R u57 Z3032 57),(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5316 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),Z6868,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2240,Z3708⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5417 u26 26) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7375 u52 52),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z2509 57),Z4102⟩,⟨⟨(R Z676 u46 46),(R (R Z5752 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u36 Z1831 36),Z7823,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2863,Z4694⟩,⟨⟨Z895,(R Z6022 u52 52),Z895,Z895⟩,Z2024,(R (R Z3123 u92 92) u128 128),(R Z5083 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5349 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 (R Z1229 u87 87) 88),Z6939,(R u88 (R Z1229 u87 87) 88),(R u88 (R Z1229 u87 87) 88)⟩,Z2274,Z3760⟩,⟨⟨(R u76 Z477 76),Z5478,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u88 Z1640 88),(R Z7576 u52 52),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R Z2637 u52 52),(R Z4254 u26 26)⟩,⟨⟨(R u7 Z722 7),(R (R Z5782 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1908,(R Z7848 u52 52),Z1908,Z1908⟩,(R u88 Z2923 88),Z4935⟩,⟨⟨Z941,Z6726,Z941,Z941⟩,(R Z2081 u100 100),Z3375,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5206 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1008 88),Z6785,(R u88 Z1008 88),(R u88 Z1008 88)⟩,(R Z2161 u46 46),Z3501⟩,⟨⟨Z298,(R Z5382 u26 26),Z298,Z298⟩,⟨(R Z1339 u94 94),Z7153,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2402,Z3829⟩,⟨⟨(R u76 Z574 76),(R (R Z5624 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1732,(R Z7632 u52 52),Z1732,Z1732⟩,(R Z2714 u114 114),Z4450⟩,⟨⟨(R u76 Z795 76),(R (R Z5813 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1962,(R (R u121 Z2964 121) u125 125),Z4989⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5276 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1098 u24 24) u54 54),Z6852,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,Z2217,Z3642⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5402 u26 26) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1391 u92 92),Z7268,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2463,Z3873⟩,⟨⟨(R u93 Z628 93),(R (R Z5716 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1813 u100 100),(R Z7801 u52 52),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2800 126),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5851 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1995 7),(R u121 Z3047 121),(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5322 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),Z6874,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u36 Z2244 36),Z3716⟩,⟨⟨(R u65 Z421 65),Z5459,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1516 62),(R Z7409 u52 52),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2547 121),Z4150⟩,⟨⟨Z689,Z5759,Z689,Z689⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z7828 u52 52),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z907,Z6370,Z907,Z907⟩,Z2044,(R u62 Z3190 62),(R (R (R Z5087 u26 26) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5364 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u88 (R Z1233 u87 87) 88),(R Z6969 u52 52),(R u88 (R Z1233 u87 87) 88),(R u88 (R Z1233 u87 87) 88)⟩,(R u76 Z2281 76),Z3776⟩,⟨⟨(R u76 Z481 76),(R (R Z5493 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1689 65),(R Z7603 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2649,(R Z4294 u26 26)⟩,⟨⟨(R u71 Z739 71),(R (R Z5787 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1920,(R u57 Z2939 57),(R Z4942 u26 26)⟩,⟨⟨Z952,Z6743,Z952,Z952⟩,(R u57 Z2089 57),Z3386,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5221 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1020 u92 92),Z6799,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R Z2183 u110 110),Z3531⟩,⟨⟨(R u71 Z320 71),(R Z5387 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1346 28),(R Z7213 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2431,Z3835⟩,⟨⟨(R u76 Z581 76),(R Z5641 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1760 u100 100),(R Z7685 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2718 u100 100) u114 114),Z4542⟩,⟨⟨Z799,Z5833,Z799,Z799⟩,(R Z1972 u110 110),(R u62 (R u57 Z2971 57) 62),Z5019⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5291 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1103 88),Z6858,(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2223,Z3658⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R (R (R Z5407 u26 26) u63 63) u114 114) u127 127),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u28 Z1403 28),Z7274,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2485,Z3877⟩,⟨⟨(R u93 Z644 93),Z5736,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1817,(R Z7810 u52 52),Z1817,Z1817⟩,(R u126 Z2813 126),Z4654⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2012 71),(R u121 Z3060 121),(R Z5073 u26 26)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5326 u26 26) u63 63) u127 127),Z141,Z141⟩,⟨(R u88 Z1221 88),(R Z6879 u52 52),(R u88 Z1221 88),(R u88 Z1221 88)⟩,(R u36 Z2250 36),Z3735⟩,⟨⟨(R u65 Z428 65),Z5468,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1580 93),(R Z7481 u52 52),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2556 u114 114),Z4170⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5770,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1893,Z7834,Z1893,Z1893⟩,(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z4905 u26 26)⟩,⟨⟨(R Z914 u114 114),(R Z6694 u52 52),(R Z914 u114 114),(R Z914 u114 114)⟩,Z2064,Z3323,(R (R Z5126 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5369 u26 26),Z270,Z270⟩,⟨(R u121 Z1265 121),(R Z6980 u52 52),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3783⟩,⟨⟨Z486,(R (R Z5505 u63 63) u127 127),Z486,Z486⟩,⟨(R u65 Z1698 65),Z7609,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2659,(R (R (R Z4312 u26 26) u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),Z5794,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,(R u57 Z2945 57),(R Z4947 u26 26)⟩,⟨⟨Z967,Z6756,Z967,Z967⟩,(R u121 Z2117 121),Z3425,(R (R Z5191 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),Z6813,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2189,Z3583⟩,⟨⟨(R u71 Z327 71),(R Z5393 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R Z7225 u52 52),Z1378,Z1378⟩,Z2440,Z3858⟩,⟨⟨(R u76 Z590 76),(R (R Z5649 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7778,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2744 u54 54),Z4570⟩,⟨⟨(R u76 Z803 76),(R Z5839 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1977,Z3018,Z5025⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1114 88),Z6864,(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2236,Z3674⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z5413 u26 26),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z7285 u52 52),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,(R (R Z2504 u110 110) u128 128),Z4062⟩,⟨⟨Z658,(R (R Z5746 u63 63) u127 127),Z658,Z658⟩,⟨(R u36 Z1823 36),(R Z7817 u52 52),(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2826,(R Z4674 u114 114)⟩,⟨⟨Z877,(R (R Z5870 u63 63) u127 127),Z877,Z877⟩,(R u71 Z2019 71),Z3105,(R Z5079 u26 26)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5344 u26 26),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u88 Z1225 88),Z6909,(R u88 Z1225 88),(R u88 Z1225 88)⟩,(R u36 Z2259 36),Z3754⟩,⟨⟨(R u76 Z467 76),(R (R Z5472 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z7499 u52 52),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R (R Z2586 u52 52) u54 54),(R Z4190 u26 26)⟩,⟨⟨(R u7 Z710 7),(R Z5777 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1900,Z7843,Z1900,Z1900⟩,(R u88 Z2914 88),Z4926⟩,⟨⟨Z922,Z6718,Z922,Z922⟩,Z2076,Z3351,(R Z5142 u114 114)⟩⟩,⟨⟨⟨Z290,(R Z5373 u26 26),Z290,Z290⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7020 u52 52),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2320 u46 46),Z3803⟩,⟨⟨(R Z515 u12 12),(R (R Z5607 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1704 65),Z7615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2663,(R Z4346 u114 114)⟩,⟨⟨Z758,Z5800,Z758,Z758⟩,Z1937,(R u121 Z2952 121),(R (R (R Z4951 u26 26) u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),Z6761,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u121 Z2125 121),Z3456,(R Z5198 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20972 ok20972)
