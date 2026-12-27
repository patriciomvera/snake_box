import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s29816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119855827992666) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989720716) (lf 1130507971215212582) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 8560036930209727168534) (lf 8523800679) (lf 8523800679))) (node (node (lf 83572548509830) (lf 954846692342661144) (lf 83572548509830) (lf 83572548509830)) (node (lf 90068884532266470469812234) (lf 7822338327135587500096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12618104419557713788950) (lf 7010429355525432049672) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244315) (lf 999903577189629984) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 94565113888808) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 112158642569292) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701903) (lf 7969786148149640167432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359067) (lf 7453340383171314171946) (lf 3359067) (lf 3359067))) (node (node (lf 119307280507017) (lf 7822230229749414133804) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235342531) (lf 1130531059214909452) (lf 15235342531) (lf 15235342531)) (node (lf 16175145191) (lf 7231871351402665394188) (lf 16175145191) (lf 16175145191)) (lf 9060515880))) (node (node (node (lf 1335431) (lf 702645107438092312) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 1008905279691817012) (lf 55528894308389) (lf 55528894308389)) (node (lf 101553310987325458780586000) (lf 1130531061228175402) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056379) (lf 1044943975268286486) (lf 2056379) (lf 2056379))) (node (node (lf 112711552868493) (lf 837755296490520604) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 8265123235300205346880) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061472918) (lf 7969669054559328321544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 8560036937906308562980) (lf 3227943) (lf 3227943))) (node (node (lf 83418980732527781374738436) (lf 1008911876090232872) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 335897) (lf 1008926170412744794) (lf 335897) (lf 335897)) (node (lf 1843297) (lf 1044943974328762376) (lf 1843297) (lf 1843297)) (node (lf 3506535) (lf 7969903263730184568880) (lf 3506535) (lf 3506535))) (node (node (lf 85232590957989897410068490) (lf 918828888695078956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127008023044291) (lf 1130494776001740822) (lf 127008023044291) (lf 127008023044291)) (node (lf 827437) (lf 909835985775837196) (lf 827437) (lf 827437)) (lf 1035926879670681652))) (node (node (node (lf 4630618117) (lf 7084360455804573614104) (lf 4630618117) (lf 4630618117)) (node (lf 11208507526) (lf 8265006138411358617658) (lf 11208507526) (lf 11208507526)) (node (lf 6107619411) (lf 1130534361105285182) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 8560036932408750424090) (lf 3318163) (lf 3318163))) (node (node (lf 647215) (lf 774704904525938716) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 8855473088855513284672) (lf 4228243495) (lf 4228243495)) (node (lf 14564384921) (lf 1044909887320227848) (lf 14564384921) (lf 14564384921)) (node (lf 3522871) (lf 8560054953404329705510) (lf 3522871) (lf 3522871))) (node (node (lf 7822230220957885309074) (lf 112156897542184) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564735) (lf 131949851967594) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 6272559594774731063308) (lf 6913040483) (lf 6913040483)) (node (lf 3408255) (lf 7969903271426765963326) (lf 3408255) (lf 3408255))) (node (node (lf 120956816408716) (lf 94566456573996) (lf 120956816408716) (lf 120956816408716)) (node (lf 50033081294923) (lf 1130507970409906202) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108085478) (lf 747678904554356756) (lf 16108085478) (lf 16108085478)) (lf 105562176782400))) (node (node (node (lf 1122439) (lf 918817891968155672) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 8855419042361449857082) (lf 57727649128485) (lf 57727649128485)) (node (lf 12544182333624451366932) (lf 1130531063778312272) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211535) (lf 108862791532576) (lf 3211535) (lf 3211535))) (node (node (lf 3288604689) (lf 864776897476165660) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011216) (lf 119855223881800) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101305051) (lf 7453232278088559411208) (lf 15101305051) (lf 15101305051)) (node (lf 3195211) (lf 909835987520667686) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768329) (lf 123152013983784) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592289) (lf 1130525561388253192) (lf 4362592289) (lf 4362592289)) (node (lf 128108608413863) (lf 6051225687487578062860) (lf 128108608413863) (lf 128108608413863)) (node (lf 1035911486239457304) (lf 999917877820375128) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 12819095703) (lf 954862082686779444) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 138002668584992) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 882787994900365334) (lf 132507124760752) (lf 132507124760752)) (lf 112159246549068)))) (node (node (node (node (lf 286731) (lf 123154362826848) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 963869283015376948) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1130522264866586662) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 8560081966206000955414) (lf 974951) (lf 974951))) (node (node (lf 352267) (lf 963853891597418520) (lf 352267) (lf 352267)) (node (lf 837764100167843978) (lf 8043735284817523802176) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122610110881943) (lf 8559955857719852957704) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178785) (lf 127556637229088) (lf 3178785) (lf 3178785))) (node (node (lf 10403111059) (lf 1008905279020367912) (lf 10403111059) (lf 10403111059)) (node (lf 516135) (lf 8486466160781729382484) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 891817188951310344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3318163) (lf 7674755355251759988778) (lf 3318163) (lf 3318163))) (node (node (lf 118757524684936) (lf 810742498040643628) (lf 118757524684936) (lf 118757524684936)) (node (lf 55531042021443) (lf 137998641659924) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181262891) (lf 8191102043237306908684) (lf 7181262891) (lf 7181262891)) (lf 9329000488))) (node (node (node (lf 1597579) (lf 702645111867277336) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1080962874132430900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132506252353741) (lf 1130514568956166192) (lf 132506252353741) (lf 132506252353741)) (node (lf 1720444884563640414) (lf 8191291199919214952470) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6346382602072256233604) (lf 963856087935942684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 8855419045659984740416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603593) (lf 693629111553441800) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162411) (lf 8560081973902582349860) (lf 3162411) (lf 3162411))) (node (node (lf 99516339626131) (lf 105561572507688) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 8855473103149164445786) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 8560199052099731406856) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342703) (lf 8560289146082511536176) (lf 3342703) (lf 3342703))) (node (node (lf 8043618171440365453450) (lf 8043744281021662281772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 138001998069782) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826572574827) (lf 675621310113693716) (lf 69826572574827) (lf 69826572574827)) (lf 918836587893719098))) (node (node (node (lf 10000343173) (lf 8486313005409049673752) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 864793391492759610) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 138002266898506) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 7231979445490303877146) (lf 3383707) (lf 3383707))) (node (node (lf 1302673) (lf 8486313007608072929308) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 1080969472141819968) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272217) (lf 7231862342004387381256) (lf 15101272217) (lf 15101272217)) (node (lf 3309881) (lf 7969786164642314584102) (lf 3309881) (lf 3309881))) (node (node (lf 5838675991) (lf 981901273039798312) (lf 5838675991) (lf 5838675991)) (node (lf 8523358271) (lf 1130488177992351752) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 891794099475218444) (lf 15504007331) (lf 15504007331)) (node (lf 3539327) (lf 7969930293024530235454) (lf 3539327) (lf 3539327))) (node (node (lf 2214846491) (lf 864790089333997620) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1130517866014703642) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 972858889278324756) (lf 1974385) (lf 1974385)) (lf 105561572507659))) (node (node (node (lf 1122313) (lf 83569595187224) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 1035930177333149754) (lf 3288670217) (lf 3288670217)) (node (lf 121510599237781) (lf 1130534363252768862) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326223) (lf 1044926379994693664) (lf 3326223) (lf 3326223))) (node (node (lf 11879456909) (lf 918820093004709916) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 131948912345160) (lf 483379) (lf 483379)) (node (lf 15101305045) (lf 8560036922513145774088) (lf 15101305045) (lf 15101305045)) (node (lf 3244369) (lf 1044943976342028326) (lf 3244369) (lf 3244369))) (node (node (lf 48929945346057) (lf 123153758814248) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567408) (lf 1130485979237498892) (lf 12953567408) (lf 12953567408)) (node (lf 131407143297191) (lf 7453178237092054122508) (lf 131407143297191) (lf 131407143297191)) (node (lf 98965106622504) (lf 8191327260602071187536) (lf 98965106622504) (lf 98965106622504))) (node (node (lf 53328528793629) (lf 1035926877187407924) (lf 53328528793629) (lf 53328528793629)) (node (lf 42336231399437) (lf 138004682096672) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 972859988789952534) (lf 2056439) (lf 2056439)) (lf 963886877550231636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 963869284760207412) (lf 11476983971) (lf 11476983971)) (node (lf 44535523156041) (lf 1130500274902138922) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781975) (lf 8191210135125922136086) (lf 16577781975) (lf 16577781975))) (node (node (lf 1400971) (lf 8855446045267516456984) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 954868681233039424) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211661586583) (lf 6124994647185017716744) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293473) (lf 6494001601647080685604) (lf 3293473) (lf 3293473))) (node (node (lf 14161240211) (lf 864793387331960872) (lf 14161240211) (lf 14161240211)) (node (lf 974871) (lf 981902373625217110) (lf 974871) (lf 974871)) (node (lf 123710025195679) (lf 891820487486242824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440993) (lf 7453340386469849055280) (lf 3440993) (lf 3440993))) (node (node (lf 32437539397651) (lf 837764097147093036) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042086981) (lf 1130507970007253012) (lf 55531042086981) (lf 55531042086981)) (node (lf 925803) (lf 7453277316283856453644) (lf 925803) (lf 925803)) (lf 94567060275244))) (node (node (node (lf 7158066364012550996100) (lf 83567715876888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 98967590576290) (lf 1035926878798266420) (lf 98967590576290) (lf 98967590576290)) (node (lf 131956429430988) (lf 1130534360165761072) (lf 131956429430988) (lf 131956429430988)) (node (lf 3162371) (lf 882790193923620890) (lf 3162371) (lf 3162371))) (node (node (lf 7527046286980775231620) (lf 85769020833820) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634421388) (lf 1008911876761583680) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106505241) (lf 747672307484590088) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309867) (lf 7453367401470543560740) (lf 3309867) (lf 3309867))) (node (node (lf 117108525703317) (lf 119852807815208) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 1080983765792981082) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212121) (lf 8781587002582412951560) (lf 123710025212121) (lf 123710025212121)) (node (lf 3539315) (lf 7969876249829001691198) (lf 3539315) (lf 3539315))) (node (node (lf 18143888236557) (lf 981879283478380588) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745221) (lf 1130525562327777302) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574799) (lf 7969669061156398088212) (lf 69826572574799) (lf 69826572574799)) (lf 102263641948218))) (node (node (node (lf 11074117765) (lf 7084387477402337886232) (lf 11074117765) (lf 11074117765)) (node (lf 3288670247) (lf 8043699252721969889338) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 138004280164456) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 909835986715361306) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 7527109337371195686940) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 1008922871206674504) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275530) (lf 8191093033839028895752) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522875) (lf 891817190964576294) (lf 3522875) (lf 3522875))) (node (node (lf 7895918115861830975622) (lf 116556688949288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115691405471) (lf 1130496974085505032) (lf 106115691405471) (lf 106115691405471)) (node (lf 13208400242012188368994) (lf 8191020978444014092300) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 83571943997464) (lf 972886384317235268) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 2080595991) (lf 8043645206227906461748) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 137999715434528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 7453250299084138692628) (lf 62129856716849) (lf 62129856716849)) (lf 119855827861576))) (node (node (node (lf 79791760533807327459983364) (lf 918817893578801176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 954868679756546112) (lf 1400875) (lf 1400875)) (node (lf 990910679573217428) (lf 6124949611188743929864) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293461) (lf 972874282441244704) (lf 3293461) (lf 3293461))) (node (node (lf 14027202705) (lf 981870487788011548) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 131948912394312) (lf 12550824099) (lf 12550824099)) (node (lf 14832803997) (lf 891806193834868744) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 8560199068592405823526) (lf 3391829) (lf 3391829))) (node (node (lf 1677893641) (lf 8456536104) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 1130494775330652172) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 855760899175350284) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105557411561483)) (node (node (lf 53330676293657) (lf 918833287144243252) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724082829) (lf 1130507971080994852) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 7010501420816051503126) (lf 2056419) (lf 2056419)) (lf 116557293273172)))) (node (node (node (node (lf 1335429) (lf 9060728932) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 981883681927544884) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 1130514568553513002) (lf 53331750395977) (lf 53331750395977)) (node (lf 2015448) (lf 7674728322658879438870) (lf 2015448) (lf 2015448))) (node (node (lf 80999653353768227677749252) (lf 1035911485635477528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 8486466149786613104704) (lf 3020251149) (lf 3020251149)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260709) (lf 7453232293481722200100) (lf 3260709) (lf 3260709))) (node (node (lf 46731190542357) (lf 102263037575208) (lf 46731190542357) (lf 46731190542357)) (node (lf 434217) (lf 117654858530902) (lf 434217) (lf 434217)) (node (lf 1008928926708973726) (lf 909835985507401736) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3359079) (lf 8560145030894435418160) (lf 3359079) (lf 3359079))) (node (node (lf 50031738707987) (lf 918828887084433452) (lf 50031738707987) (lf 50031738707987)) (node (lf 954875284410613892) (lf 1130534358286712852) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 925797) (lf 7453367388276404027404) (lf 925797) (lf 925797)) (lf 981879286095626284))) (node (node (node (lf 2483101701) (lf 83569594925080) (lf 2483101701) (lf 2483101701)) (node (lf 2751782947) (lf 864793387868880954) (lf 2751782947) (lf 2751782947)) (node (lf 131956429430928) (lf 1130517868430622782) (lf 131956429430928) (lf 131956429430928)) (node (lf 3227907) (lf 7453223280784909303834) (lf 3227907) (lf 3227907))) (node (node (lf 647185) (lf 774704902646890524) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 105560230625344) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 909801896485847048) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 8781559996377811468324) (lf 3309873) (lf 3309873))) (node (node (lf 117110136348821) (lf 131948912115752) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078618) (lf 1080987064327864416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958095064) (lf 5682263784414951669772) (lf 123709958095064) (lf 123709958095064)) (node (lf 3219847) (lf 972886383914582078) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 94565114347564) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 1130493676758532122) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324271) (lf 7231817312605183361044) (lf 69826438324271) (lf 69826438324271)) (lf 105562176553024))) (node (node (node (lf 13221798021) (lf 864774698050256920) (lf 13221798021) (lf 13221798021)) (node (lf 7046766631) (lf 963872583295090746) (lf 7046766631) (lf 7046766631)) (node (lf 1744981) (lf 1130525565817438282) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 909817289648668704) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 8855274910680699322396) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 117654858416200) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029675210) (lf 6494001586253917896712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277119) (lf 8560145025396877279270) (lf 3277119) (lf 3277119))) (node (node (lf 1253401) (lf 1008926169741606952) (lf 1253401) (lf 1253401)) (node (lf 12886466718) (lf 138001997955080) (lf 12886466718) (lf 12886466718)) (node (lf 128108608643271) (lf 6051207673089068548108) (lf 128108608643271) (lf 128108608643271)) (node (lf 1008889885857349639) (lf 999910181238980682) (lf 1008889885857349639) (lf 1008889885857349639))) (node (node (lf 6375858207) (lf 864790091615698996) (lf 6375858207) (lf 6375858207)) (node (lf 981896882577490058) (lf 138001460477984) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507191877809) (lf 972886381096009748) (lf 132507191877809) (lf 132507191877809)) (lf 9060728904))) (node (node (node (lf 684626317392527492) (lf 7896161310237346398232) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831894059) (lf 105559827742784) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587159) (lf 7674476113383164837896) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277079) (lf 108864402341920) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 954857684640038952) (lf 1812111379) (lf 1812111379)) (node (lf 1387137825643986964) (lf 8043744298613848326220) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 8781415865796572561416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 8560262118987189125158) (lf 3408215) (lf 3408215))) (node (node (lf 5972959257) (lf 131948912394280) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 138001997987852) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498665) (lf 972854491231813644) (lf 57731273498665) (lf 57731273498665)) (lf 117656804573224)) (node (node (lf 87046201075363972919787536) (lf 8265096207105371308084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 121509793800333) (lf 1130531060825522212) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859763) (lf 891803995751104534) (lf 1859763) (lf 1859763)) (lf 1035945571099918422))))) (node (node (node (node (node (lf 286725) (lf 119856096428122) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 954862085505450036) (lf 2886000675) (lf 2886000675)) (node (lf 5436465227) (lf 138001998200870) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 7453250300183650320406) (lf 8523800663) (lf 8523800663))) (node (node (lf 1138699) (lf 8043744270026546003992) (lf 1138699) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8265060184905422045248) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12618104422856315822102) (lf 7453151213295266594824) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 3277083) (lf 108864805044256) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 918833285130780712) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 1080976068272013388) (lf 12148048020) (lf 12148048020)) (node (lf 52232909938767) (lf 8560081958509419560968) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391835) (lf 7453367404769078444074) (lf 3391835) (lf 3391835))) (node (node (lf 119307280490633) (lf 7896017206044386557996) (lf 119307280490633) (lf 119307280490633)) (node (lf 15235375299) (lf 1130534357749841932) (lf 15235375299) (lf 15235375299)) (node (lf 16108036326) (lf 891803995080015884) (lf 16108036326) (lf 16108036326)) (lf 126452897726504))) (node (node (node (lf 1597575) (lf 6346382606463792283672) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 1008905281033994292) (lf 55528894341157) (lf 55528894341157)) (node (lf 101553901283135817486237712) (lf 1130534359763107882) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056413) (lf 7674755344256643710998) (lf 2056413) (lf 2056413))) (node (node (lf 112710479093893) (lf 864776894657396764) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 981890278594658368) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798001593970114710) (lf 8191029983444245594120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 8781397866791225835556) (lf 3260711) (lf 3260711))) (node (node (lf 83418980840614172431630340) (lf 105559827677224) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362510377) (lf 8855446081551400173658) (lf 4362510377) (lf 4362510377)) (node (lf 53332690018385) (lf 1071965572093034504) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539303) (lf 8191264192615101841456) (lf 3539303) (lf 3539303))) (node (node (lf 6862900449933387776138) (lf 918828889097732140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117661100425350) (lf 1130496975025029142) (lf 117661100425350) (lf 117661100425350)) (node (lf 630829) (lf 936857583540109324) (lf 630829) (lf 630829)) (lf 98965107228724))) (node (node (node (lf 2483200005) (lf 7896017195049270280216) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 8486367067296275890234) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107586627) (lf 138001998446660) (lf 6107586627) (lf 6107586627)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 81605370723245044590002182) (lf 774704904928591900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1035933475868033088) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 6125057697579801018376) (lf 15101272277) (lf 15101272277)) (node (lf 3211577) (lf 7231916401692590342182) (lf 3211577) (lf 3211577))) (node (node (lf 7822230220957683957892) (lf 112157300195368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592315) (lf 1130480481410842632) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (node (lf 3441023) (lf 8191264200311683235902) (lf 3441023) (lf 3441023))) (node (node (lf 990878240020267148) (lf 7084387492795500675124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829174317131) (lf 1130511268944838682) (lf 58829174317131) (lf 58829174317131)) (node (lf 1966319) (lf 855765297221861396) (lf 1966319) (lf 1966319)) (lf 1035933476472012864))) (node (node (node (lf 1237127) (lf 954846689523990552) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 981886981804605498) (lf 2751766537) (lf 2751766537)) (node (lf 1531272257522401300) (lf 1130534362313244752) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 909818389160312864) (lf 3244303) (lf 3244303))) (node (node (lf 5436088337) (lf 864776898818342940) (lf 5436088337) (lf 5436088337)) (node (lf 131954281685136) (lf 123152416637000) (lf 131954281685136) (lf 131954281685136)) (node (lf 14832853205) (lf 7674593206973476683784) (lf 14832853205) (lf 14832853205)) (node (lf 3260747) (lf 936857585284939814) (lf 3260747) (lf 3260747))) (node (node (lf 2214797335) (lf 1035951066443415592) (lf 2214797335) (lf 2214797335)) (node (lf 35738356162593) (lf 1130531058946473992) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080947482513244184) (lf 1044953874094162008) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 14966579351) (lf 963869282075738164) (lf 14966579351) (lf 14966579351)) (node (lf 44535388921925) (lf 138003205521440) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506722107568) (lf 108861717741590) (lf 132506722107568) (lf 132506722107568)) (lf 1080976069815566412)))) (node (node (node (node (lf 286739) (lf 1035951068658057312) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 8486466143189543338036) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1130525563401519142) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 891817189890834454) (lf 974935) (lf 974935))) (node (node (lf 614411) (lf 8265123213309972791320) (lf 614411) (lf 614411)) (node (lf 102266058326154) (lf 8265096213702441074752) (lf 102266058326154) (lf 102266058326154)) (node (lf 135804250415303) (lf 5682272789415183171592) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211553) (lf 936859778536783904) (lf 3211553) (lf 3211553))) (node (node (lf 12013723795) (lf 98962757812264) (lf 12013723795) (lf 12013723795)) (node (lf 516119) (lf 116555346903124) (lf 516119) (lf 516119)) (node (lf 105785658228184424664121374) (lf 7453340364479616499720) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342687) (lf 7969903260431649685546) (lf 3342687) (lf 3342687))) (node (node (lf 118757524668552) (lf 7084387488397454164012) (lf 118757524668552) (lf 118757524668552)) (node (lf 46734412161093) (lf 1130493676355878932) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801067) (lf 8560036924712169029644) (lf 61030076801067) (lf 61030076801067)) (lf 131950455947304))) (node (node (node (lf 1335443) (lf 702645113209454616) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 98964503035956) (lf 99517413499043) (lf 99517413499043)) (node (lf 123709085556881) (lf 1130517867491098672) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563640382) (lf 738675003700281370) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7526974222789667537028) (lf 981870486713860124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634470564) (lf 981890280339488832) (lf 96768634470564) (lf 96768634470564)) (node (lf 48934106603545) (lf 7453178234893030866952) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195179) (lf 7453340379872779288612) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283283) (lf 112155286896680) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576050203) (lf 1035947769519194202) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315920) (lf 8781559980984648679432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3482023) (lf 891820491110121534) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 8265105209906579554348) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852101) (lf 1130514567211335702) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 7010438369321756573716) (lf 62129856929871) (lf 62129856929871)) (lf 981886982408585274))) (node (node (node (lf 11074084997) (lf 810731502924365848) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 918836583665827898) (lf 2751782949) (lf 2751782949)) (node (lf 14295916691) (lf 138002669551696) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7453340374375221149722) (lf 3178761) (lf 3178761))) (node (node (lf 1302667) (lf 810733701947621404) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 954875276826345544) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008925627905638552) (lf 891802895299936264) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3359035) (lf 8191147093527231856678) (lf 3359035) (lf 3359035))) (node (node (lf 84023517438318590189256710) (lf 1008922871206674472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 137997836353544) (lf 8523341883) (lf 8523341883)) (node (lf 13134550210374361710628) (lf 7453151215494289850380) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 83571943735320) (lf 8191291221909447508030) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 2214846487) (lf 7527136372163099492404) (lf 2214846487) (lf 2214846487)) (node (lf 58829979639883) (lf 1130525562596212762) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 7453223277486374420500) (lf 7584210993) (lf 7584210993)) (lf 112155286896647))) (node (node (node (lf 40134926016521) (lf 1035911484024619032) (lf 40134926016521) (lf 40134926016521)) (node (lf 7046832169) (lf 102263037968442) (lf 7046832169) (lf 7046832169)) (node (lf 119311307415701) (lf 1130534363923857512) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 1071947978161569824) (lf 3178773) (lf 3178773))) (node (node (lf 14026940557) (lf 8486457122796149047324) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 126450951569480) (lf 12550840499) (lf 12550840499)) (node (lf 15101305037) (lf 8781397851398063046664) (lf 15101305037) (lf 15101305037)) (node (lf 3293521) (lf 7674755353052736733222) (lf 3293521) (lf 3293521))) (node (node (lf 5972893719) (lf 126450683117608) (lf 5972893719) (lf 5972893719)) (node (lf 1581246) (lf 1130488178260787212) (lf 1581246) (lf 1581246)) (node (lf 135805189808295) (lf 7969687071156861091852) (lf 135805189808295) (lf 135805189808295)) (lf 102263641554984)) (node (node (lf 35736342732825) (lf 98963160629300) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388872717) (lf 1130494776941264932) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 999881586956828694) (lf 2023651) (lf 2023651)) (lf 1008922873824018516)))) (node (node (node (node (lf 1106053) (lf 9329000548) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 8265123228703135580212) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412365) (lf 1130507971483648042) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577798361) (lf 8560145016600784257046) (lf 16577798361) (lf 16577798361))) (node (node (lf 1663115) (lf 1008889887871205400) (lf 1663115) (lf 1663115)) (node (lf 3288703019) (lf 954868682575216704) (lf 3288703019) (lf 3288703019)) (node (lf 135804653068487) (lf 6272568599774962565128) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 981886979388424232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228177943) (lf 8855419057754612645974) (lf 4228177943) (lf 4228177943)) (node (lf 123710025162911) (lf 7453367386077380771848) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490145) (lf 7674701315354766327856) (lf 3490145) (lf 3490145))) (node (node (lf 50029725442067) (lf 7527136367765052981292) (lf 50029725442067) (lf 50029725442067)) (node (lf 117111747289283) (lf 138001998053396) (lf 117111747289283) (lf 117111747289283)) (node (lf 876645) (lf 8560081960708442816524) (lf 876645) (lf 876645)) (lf 954857688062918700))) (node (node (node (lf 1089541) (lf 954846689523728408) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 1080962874132480052) (lf 94569074278532) (lf 94569074278532)) (node (lf 123159329734800) (lf 1130511271360757822) (lf 123159329734800) (lf 123159329734800)) (node (lf 3187075) (lf 909811792090497050) (lf 3187075) (lf 3187075))) (node (node (lf 139275) (lf 85770363011100) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 8855446067257749012544) (lf 3288719403) (lf 3288719403)) (node (lf 53332287332425) (lf 855758700152094728) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178801) (lf 909835987386449956) (lf 3178801) (lf 3178801))) (node (node (lf 99516071190661) (lf 123151745351720) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276699) (lf 123152416669792) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 8560289124092278980616) (lf 123710025179345) (lf 123710025179345)) (node (lf 3252619) (lf 8191237178713918963774) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 981879283881033772) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 1130531059885998102) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438324327) (lf 6051225691885624573972) (lf 69826438324327) (lf 69826438324327)) (lf 102263910383674))) (node (node (node (lf 13221601413) (lf 837753102030815256) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 918836585679126586) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698569923) (lf 138004682817646) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 7674755346455666966554) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 8043618171436002656284) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491159056) (lf 116555346772040) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558297154224275482) (lf 8560027915313891016712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162431) (lf 7453340380972290916390) (lf 3162431) (lf 3162431))) (node (node (lf 963853893275631750) (lf 1008923970718318632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105565935583390) (lf 1130500272620437512) (lf 105565935583390) (lf 105565935583390)) (node (lf 108203214782563847118798886) (lf 8559955859918876213260) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 918817895927611416) (lf 999907982081507396) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 4228112411) (lf 8265006135112823734324) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 137999849668640) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454063665) (lf 7453277320681902964756) (lf 62129454063665) (lf 62129454063665)) (lf 123154362794056))) (node (node (node (lf 79791760605864921497911300) (lf 8486421091800106762264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 963875879145504832) (lf 32438747504683) (lf 32438747504683)) (node (lf 972894631594852500) (lf 7231754255613330292744) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162391) (lf 999895880608120864) (lf 3162391) (lf 3162391))) (node (node (lf 936845489248239752) (lf 981870489130188828) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12550824083) (lf 8456585288) (lf 12550824083) (lf 12550824083)) (node (lf 14832738461) (lf 7453250292487068925960) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 8781559997477323096102) (lf 3424597) (lf 3424597))) (node (node (lf 5972893717) (lf 126450951569448) (lf 5972893717) (lf 5972893717)) (node (lf 5033730115) (lf 1130496974353940492) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 882782497342226444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 105562444922920)) (node (node (lf 87045020344130017658339344) (lf 8855355988668131672116) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121510062301381) (lf 138001998184484) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056403) (lf 7453223278585886048278) (lf 2056403) (lf 2056403)) (lf 981902375571374166)))) (node (node (node (node (lf 1597573) (lf 1080990363466727526) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 8855419039062914973748) (lf 1351717) (lf 1351717)) (node (lf 62127843418185) (lf 1130517867088445482) (lf 62127843418185) (lf 62127843418185)) (node (lf 16510681304) (lf 936857584211197974) (lf 16510681304) (lf 16510681304))) (node (node (lf 81000833945388945089052676) (lf 83571340296216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 963875880487796800) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 891795198718427144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309861) (lf 7674593222366639472676) (lf 3309861) (lf 3309861))) (node (node (lf 46732801155093) (lf 105557948629032) (lf 46732801155093) (lf 46732801155093)) (node (lf 434201) (lf 1080981565830152278) (lf 434201) (lf 434201)) (node (lf 123160269373598) (lf 936857583271673864) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408231) (lf 7453367408067613327408) (lf 3408231) (lf 3408231))) (node (node (lf 85231410240267290920763402) (lf 94564711465004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 112163408068740) (lf 1130488178931875862) (lf 112163408068740) (lf 112163408068740)) (node (lf 925773) (lf 7674728317161321299980) (lf 925773) (lf 925773)) (lf 1035922481355735084))) (node (node (node (lf 4630585349) (lf 83569997578264) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 7822284280641524072506) (lf 3154452519) (lf 3154452519)) (node (lf 1728595) (lf 1130522266477199422) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 891803996019539994) (lf 3252619) (lf 3252619))) (node (node (lf 385035) (lf 7527046286976412385308) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 1080969471202197568) (lf 3154468903) (lf 3154468903)) (node (lf 14564384981) (lf 936823494652723208) (lf 14564384981) (lf 14564384981)) (node (lf 3326257) (lf 8560289139485441769508) (lf 3326257) (lf 3326257))) (node (node (lf 117110136283269) (lf 8456306728) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998013082) (lf 126450951569508) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709958095056) (lf 666609712812425228) (lf 123709958095056) (lf 123709958095056)) (node (lf 3416479) (lf 999907981678854206) (lf 3416479) (lf 3416479))) (node (node (lf 121506572181645) (lf 1080958476085919788) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874249) (lf 1130494776270176282) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332299202606) (lf 7453178241490100633620) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 954868683179196480))) (node (node (node (lf 73735) (lf 864774698452910104) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 8265123232001670463546) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 1130531063375659082) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 765703198936973344) (lf 3260685) (lf 3260685))) (node (node (lf 2214731785) (lf 837755301054070812) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 117656200593480) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 7010510420318724866056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 891820489499508774) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 119853479051304) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819316894) (lf 1130514566271811592) (lf 12819316894) (lf 12819316894)) (node (lf 131407277777095) (lf 7231799293808627335180) (lf 131407277777095) (lf 131407277777095)) (node (lf 1008889888475185176) (lf 1044946177512767562) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 10671579287) (lf 8855301945472603127860) (lf 10671579287) (lf 10671579287)) (node (lf 112163810721930) (lf 138001863180320) (lf 112163810721930) (lf 112163810721930)) (node (lf 132506789224625) (lf 7674755343157132083220) (lf 132506789224625) (lf 132506789224625)) (lf 963882479503720524))) (node (node (node (lf 684626317392527492) (lf 8265096191712208519192) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90067113590792198824411146) (lf 1035933474257174592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 8559919828922833928200) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 909831583300042784) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 963864884028997672) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 981896877409255500) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034767) (lf 7231916385199915925512) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424599) (lf 8560289140584953397286) (lf 3424599) (lf 3424599))) (node (node (lf 5972893705) (lf 8456585256) (lf 5972893705) (lf 5972893705)) (node (lf 15235326147) (lf 1130514566540247052) (lf 15235326147) (lf 15235326147)) (node (lf 57731273269289) (lf 6125057699778824273932) (lf 57731273269289) (lf 57731273269289)) (lf 117657073008680)) (node (node (lf 87046201075363972785569808) (lf 954862083760619572) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 936861435992506508) (lf 1130534359360454692) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 7453232285785140805654) (lf 1728691) (lf 1728691)) (lf 1080981567373705302))))) (node (node (node (node (node (lf 548869) (lf 119855828156506) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 8043744285419708792884) (lf 3422904355) (lf 3422904355)) (node (lf 6376005711) (lf 1130514568285077542) (lf 6376005711) (lf 6376005711)) (node (lf 1040503) (lf 891809493309325334) (lf 1040503) (lf 1040503))) (node (node (lf 106507) (lf 8265105198911463276568) (lf 106507) (lf 106507)) (node (lf 94569476931722) (lf 8855355995265201438784) (lf 94569476931722) (lf 94569476931722)) (node (lf 119311441748167) (lf 7969660047360073564168) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293467) (lf 111063962566688) (lf 3293467) (lf 3293467))) (node (node (lf 12013707411) (lf 954862082686615592) (lf 12013707411) (lf 12013707411)) (node (lf 417831) (lf 112158642618444) (lf 417831) (lf 417831)) (node (lf 69825364451415) (lf 8781442887394336833544) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440987) (lf 1044943976610463786) (lf 3440987) (lf 3440987))) (node (node (lf 84122707067016) (lf 810742497637990444) (lf 84122707067016) (lf 84122707067016)) (node (lf 8338874188302428700867) (lf 1130485979774369812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960523) (lf 7453232280287582666764) (lf 7449960523) (lf 7449960523)) (lf 126453166161960))) (node (node (node (lf 1204363) (lf 7526974227183351070744) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1035926877187637300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 101553901350691461298487312) (lf 1130507971886301232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2048220) (lf 8191264178321450680342) (lf 2048220) (lf 2048220))) (node (node (lf 112711552835717) (lf 85766739132444) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119232770189) (lf 8486484164185122619456) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 8559964864919107715080) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863))) (node (node (lf 99516071190675) (lf 105560230330408) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557105689) (lf 1008926171754922074) (lf 3557105689) (lf 3557105689)) (node (lf 53332690018337) (lf 7674755336560062316552) (lf 53332690018337) (lf 53332690018337)) (node (lf 3285391) (lf 8560199074089963962416) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 918828890439909420) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126457193447558) (lf 1130500273559961622) (lf 126457193447558) (lf 126457193447558)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999)) (lf 864793387331960839))) (node (node (node (lf 4630814725) (lf 8264952076524132401176) (lf 4630814725) (lf 4630814725)) (node (lf 15436406918) (lf 864793390150582330) (lf 15436406918) (lf 15436406918)) (node (lf 14430150867) (lf 1130514570298343492) (lf 14430150867) (lf 14430150867)) (node (lf 3449251) (lf 7453277323980437848090) (lf 3449251) (lf 3449251))) (node (node (lf 1187979) (lf 7822230220953321111580) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1080969471202246720) (lf 7449600047) (lf 7449600047)) (node (lf 123709622493337) (lf 6272631650169745866760) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227961) (lf 891809494383067174) (lf 3227961) (lf 3227961))) (node (node (lf 7822230220957885309060) (lf 1080976068271767592) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823350956091) (lf 1130484879457419272) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024067) (lf 7010429357724455305228) (lf 6913024067) (lf 6913024067)) (node (lf 3473791) (lf 8560199081786545356862) (lf 3473791) (lf 3473791))) (node (node (lf 120956816359564) (lf 8264979113515059462196) (lf 120956816359564) (lf 120956816359564)) (node (lf 50032947060803) (lf 138001998102554) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085478) (lf 882786895388737556) (lf 16108085478) (lf 16108085478)) (lf 105562445267008))) (node (node (node (lf 1368199) (lf 963853888912949272) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1008908579568877626) (lf 7046766629) (lf 7046766629)) (node (lf 119311307530389) (lf 1130534362850115672) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 936839987327189024) (lf 3260687) (lf 3260687))) (node (node (lf 5436219409) (lf 918820090991411228) (lf 5436219409) (lf 5436219409)) (node (lf 434227) (lf 123153758814280) (lf 434227) (lf 434227)) (node (lf 14832853197) (lf 7969741112153366380552) (lf 14832853197) (lf 14832853197)) (node (lf 3178833) (lf 972886382303969318) (lf 3178833) (lf 3178833))) (node (node (lf 48930482233367) (lf 123152416636968) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362477601) (lf 1130534357481406472) (lf 4362477601) (lf 4362477601)) (node (lf 127008828350631) (lf 7010456379322219577356) (lf 127008828350631) (lf 127008828350631)) (node (lf 83571944439832) (lf 1044957172629045342) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 14966841503) (lf 981883680853655604) (lf 14966841503) (lf 14966841503)) (node (lf 5436448843) (lf 138003608223776) (lf 5436448843) (lf 5436448843)) (node (lf 679987) (lf 909809593067241494) (lf 679987) (lf 679987)) (lf 112159246762060)))) (node (node (node (node (lf 548883) (lf 1080987064931844192) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 963869283418030132) (lf 12013838499) (lf 12013838499)) (node (lf 7449862223) (lf 1130531060959739942) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 7453340372176197894166) (lf 2023655) (lf 2023655))) (node (node (lf 1155211) (lf 981868290106933272) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 954868680830386240) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 675614713043927048) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244321) (lf 972888576092618784) (lf 3244321) (lf 3244321))) (node (node (lf 14161207443) (lf 98963160465448) (lf 14161207443) (lf 14161207443)) (node (lf 319511) (lf 1035944469642133588) (lf 319511) (lf 319511)) (node (lf 105785658228184424395685918) (lf 7969849198544423469064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375457) (lf 8191264189316566958122) (lf 3375457) (lf 3375457))) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 1130494775867523092) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 7231889365801174908940) (lf 61030076604459) (lf 61030076604459)) (lf 9329164328))) (node (node (node (lf 1597587) (lf 810731499300388888) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1035926877456089140) (lf 99517413499013) (lf 99517413499013)) (node (lf 132505178579089) (lf 1130525564072607792) (lf 132505178579089) (lf 132505178579089)) (node (lf 1720444884563509310) (lf 747682203089240090) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7527046280383705464964) (lf 1008892084880736284) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96768634470540) (lf 1008911876358930496) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287348809) (lf 8191047997842755108872) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244331) (lf 7969849213937586257956) (lf 3244331) (lf 3244331))) (node (node (lf 86321931657349) (lf 116553870278696) (lf 86321931657349) (lf 86321931657349)) (node (lf 1414164371814629418) (lf 1080983764853407834) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315872) (lf 8191291192222633558024) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359091) (lf 7453367415764194721854) (lf 3359091) (lf 3359091))) (node (node (lf 1286173) (lf 963864884968865836) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 1130517865746268182) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 891795199523733524) (lf 62129856929839) (lf 62129856929839)) (lf 981886982677020730))) (node (node (node (lf 13221568645) (lf 8855247886883911794712) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 981886979388538938) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 138003206422616) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 810733703289798684) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 981896874993221704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3391803) (lf 8560081975002093977638) (lf 3391803) (lf 3391803))) (node (node (lf 118207768879251) (lf 116554944118824) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705567) (lf 1130493675550572552) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (node (lf 810731504870522904) (lf 8191327250706466537534) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 4228128799) (lf 7822284277342989189172) (lf 4228128799) (lf 4228128799)) (node (lf 58829979607107) (lf 1130531060154433562) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913489) (lf 7453232284685629177876) (lf 62129856913489) (lf 62129856913489)) (lf 116557292929096))) (node (node (node (lf 40134926082057) (lf 1080947480969412632) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128457) (lf 1080966173606936634) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510330671253) (lf 5460866824533992112136) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 909820588183601184) (lf 3195157) (lf 3195157))) (node (node (lf 11879456905) (lf 954848891365916700) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 1080990361923141704) (lf 12148170915) (lf 12148170915)) (node (lf 15101304989) (lf 6494019600652427411464) (lf 15101304989) (lf 15101304989)) (node (lf 3342673) (lf 7969903258232626429990) (lf 3342673) (lf 3342673))) (node (node (lf 18143619751945) (lf 7114358824) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953567408) (lf 137998104789004) (lf 12953567408) (lf 12953567408)) (node (lf 9076870068535266394310) (lf 738667307118886924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 102263909990440)) (node (node (lf 53328528777241) (lf 98964502806580) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082885) (lf 1130496975964553252) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 1044917583901622294) (lf 2023635) (lf 2023635)) (lf 116557293060180)))) (node (node (node (node (lf 1138821) (lf 131950455947364) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 981883681524891700) (lf 15235080355) (lf 15235080355)) (node (lf 53331750412361) (lf 1130511270018580522) (lf 53331750412361) (lf 53331750412361)) (node (lf 16510681304) (lf 891820488425766934) (lf 16510681304) (lf 16510681304))) (node (node (lf 1155085) (lf 83569998069784) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8043744292016778559552) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 6493929528659879837704) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195173) (lf 7231871364596804927524) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 1008908577555300392) (lf 1220629) (lf 1220629)) (node (lf 11437512784544167936022) (lf 8855446079352376918102) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 122610245099679) (lf 7674728314962298044424) (lf 122610245099679) (lf 122610245099679)) (node (lf 3514795) (lf 7969849220534656024624) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 864785693569187884) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289221) (lf 1130514567077117972) (lf 117111747289221) (lf 117111747289221)) (node (lf 876621) (lf 7453340366678639755276) (lf 876621) (lf 876621)) (lf 963864887317676076))) (node (node (node (lf 872488965) (lf 963853888912687128) (lf 872488965) (lf 872488965)) (node (lf 98967120789636) (lf 98964503085108) (lf 98967120789636) (lf 98967120789636)) (node (lf 131955422757008) (lf 138001998397502) (lf 131955422757008) (lf 131955422757008)) (node (lf 3195139) (lf 972862187813208090) (lf 3195139) (lf 3195139))) (node (node (lf 253969) (lf 6641602571436743295004) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 1008911878103760960) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 882780298318970888) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211569) (lf 7674755351953225105444) (lf 3211569) (lf 3211569))) (node (node (lf 117110136316053) (lf 6711476264) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 1080987063388291168) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961617) (lf 8781695088973470040072) (lf 123709890961617) (lf 123709890961617)) (node (lf 3449251) (lf 909835989131280446) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 981879285223211052) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259970569) (lf 1130534358420930582) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076833871) (lf 6125012668180596998164) (lf 61030076833871) (lf 61030076833871)) (lf 102263642112058))) (node (node (node (lf 11074183301) (lf 8043645190834743672856) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 8043744288718243676218) (lf 57727649128487) (lf 57727649128487)) (node (lf 14698569875) (lf 1130517869235929162) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7969903251635556663322) (lf 3178765) (lf 3178765))) (node (node (lf 2214731789) (lf 8264979100320919928860) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 981902372551442504) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733439179) (lf 8781388844198808289288) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211583) (lf 7969849215037097885734) (lf 3211583) (lf 3211583))) (node (node (lf 963857191877664902) (lf 117654858416168) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12886466746) (lf 1130507969201946632) (lf 12886466746) (lf 12886466746)) (node (lf 13208400238713586335782) (lf 8781316788803793485836) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 954846692946640920) (lf 1044943978355294276) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 6375596059) (lf 864790091213045812) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 138000118136864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192074449) (lf 8560081965106489327636) (lf 132507192074449) (lf 132507192074449)) (lf 9060515912))) (node (node (node (lf 79791760605869320014209030) (lf 918817893981454360) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 58827026571307) (lf 981890277923422272) (lf 58827026571307) (lf 58827026571307)) (node (lf 990909030104334484) (lf 891789701160206344) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211543) (lf 1044931877552914464) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 1035913683316555804) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 131949851967560) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 7674611221371986198536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473749) (lf 8191291208715307974694) (lf 3473749) (lf 3473749))) (node (node (lf 2214797321) (lf 1080990361923141672) (lf 2214797321) (lf 2214797321)) (node (lf 13356277955) (lf 1130500272888872972) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 108861046652940) (lf 1908841) (lf 1908841)) (lf 9060286504)) (node (node (lf 87046200935750735069642768) (lf 7896161325630509187124) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 114912724033677) (lf 1130514568150859812) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056371) (lf 8560027923010472411158) (lf 2056371) (lf 2056371)) (lf 1008923973335646294)))) (node (node (node (node (lf 1138823) (lf 131950724382826) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 981883683269722164) (lf 29140078370853) (lf 29140078370853)) (node (lf 62128917192781) (lf 1130522265135022122) (lf 62128917192781) (lf 62128917192781)) (node (lf 1900760) (lf 972886381230227478) (lf 1900760) (lf 1900760))) (node (node (lf 81000834017446539126980612) (lf 774704900767809564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 8855401031261475225664) (lf 3288703013) (lf 3288703013)) (node (lf 9076798002144061571222) (lf 7453160220494521352200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 954868679756480552) (lf 46732801187861) (lf 46732801187861)) (node (lf 532521) (lf 117656200757334) (lf 532521) (lf 532521)) (node (lf 123160269340830) (lf 972886380290703368) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424615) (lf 909835988191756336) (lf 3424615) (lf 3424615))) (node (node (lf 85232590831888008332066826) (lf 7896125292435443646508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 116561454579844) (lf 137998775877654) (lf 116561454579844) (lf 116561454579844)) (node (lf 925741) (lf 8560172032700990390284) (lf 925741) (lf 925741)) (lf 963869285364187188))) (node (node (node (lf 1409392645) (lf 6641602569237720039448) (lf 1409392645) (lf 1409392645)) (node (lf 6912548903) (lf 7896071256936496496698) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 1130525565012131902) (lf 5839167571) (lf 5839167571)) (node (lf 3285391) (lf 7453232287984164061210) (lf 3285391) (lf 3285391))) (node (node (lf 647179) (lf 7895981168451274506268) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 105561572802624) (lf 4228243499) (lf 4228243499)) (node (lf 15101272279) (lf 972852292208558088) (lf 15101272279) (lf 15101272279)) (node (lf 3375413) (lf 6494019617145101828134) (lf 3375413) (lf 3375413))) (node (node (lf 6641530511650192507012) (lf 954875276826345512) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126002723126591642) (lf 131948912394340) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958062288) (lf 6051198665889813790732) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359103) (lf 1044943977952641086) (lf 3359103) (lf 3359103))) (node (node (lf 86321998758028) (lf 94566456524844) (lf 86321998758028) (lf 86321998758028)) (node (lf 57730333745161) (lf 1130496975293464602) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361574202983892762670) (lf 7969687075554907602964) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1008911878707740736))) (node (node (node (lf 188423) (lf 8855301930079440338968) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 8486484160886587736122) (lf 3288670245) (lf 3288670245)) (node (lf 1531272257522516036) (lf 1130534361910591562) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 855775192826560544) (lf 3293453) (lf 3293453))) (node (node (lf 3288473609) (lf 8043645193033766928412) (lf 3288473609) (lf 3288473609)) (node (lf 105564995944592) (lf 1008926169741606984) (lf 105564995944592) (lf 105564995944592)) (node (lf 9224362949183415074970) (lf 7231871349203642138632) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 7453367402570055188518) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 119853881704488) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 1130517864806744072) (lf 1581121) (lf 1581121)) (node (lf 131407277777063) (lf 7453160222693544607756) (lf 131407277777063) (lf 131407277777063)) (node (lf 1008889885857349643) (lf 972891882009591888) (lf 1008889885857349643) (lf 1008889885857349643))) (node (node (lf 12819095707) (lf 864790092957876276) (lf 12819095707) (lf 12819095707)) (node (lf 119860459298954) (lf 16845946912) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507124957392) (lf 7453178242589612261398) (lf 132507124957392) (lf 132507124957392)) (lf 981896878281670732))) (node (node (node (lf 79174032212100) (lf 8486457120597125791768) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 105560230395968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856315822162) (lf 5534689829625983565832) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3162395) (lf 936853181466918944) (lf 3162395) (lf 3162395))) (node (node (lf 3422773267) (lf 1008900880973791272) (lf 3422773267) (lf 3422773267)) (node (lf 12148162724) (lf 112157300392012) (lf 12148162724) (lf 12148162724)) (node (lf 69825498701915) (lf 891809492369801224) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473751) (lf 8781695105466144456742) (lf 3473751) (lf 3473751))) (node (node (lf 84122774184073) (lf 131949851967528) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 1130517865075179532) (lf 13624729795) (lf 13624729795)) (node (lf 57731139051561) (lf 7231862344203410636812) (lf 57731139051561) (lf 57731139051561)) (lf 119856096297000)) (node (node (lf 1335331) (lf 8486457135990288580660) (lf 1335331) (lf 1335331)) (node (lf 990906280989769868) (lf 1130496976098770982) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1126035161941164210) (lf 7969741119849947774998) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 117656804900950))))) (node (node (node (node (node (lf 155659) (lf 119856096591962) (lf 155659) (lf 155659)) (node (lf 6644129827) (lf 8265105214304626065460) (lf 6644129827) (lf 6644129827)) (node (lf 7449747535) (lf 1130517866820010022) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 7453277321781414592534) (lf 7986798679) (lf 7986798679))) (node (node (lf 221195) (lf 8486466127796380549144) (lf 221195) (lf 221195)) (node (lf 102266125508746) (lf 7896161332227578953792) (lf 102266125508746) (lf 102266125508746)) (node (lf 122610110881991) (lf 8191020976244990836744) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440925) (lf 114362497499168) (lf 3440925) (lf 3440925))) (node (node (lf 14161191059) (lf 963869282075574312) (lf 14161191059) (lf 14161191059)) (node (lf 417815) (lf 8265105231896812109908) (lf 417815) (lf 417815)) (node (lf 69825364451407) (lf 7231979435594699227144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277151) (lf 1071965574374735914) (lf 3277151) (lf 3277151))) (node (node (lf 118757524684948) (lf 8486313016404165951532) (lf 118757524684948) (lf 118757524684948)) (node (lf 1613893) (lf 1130488178797658132) (lf 1613893) (lf 1613893)) (node (lf 7449960491) (lf 7969741114352389636108) (lf 7449960491) (lf 7449960491)) (lf 9060565032))) (node (node (node (lf 1335435) (lf 8486204919017992585240) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 98963160858676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 101553901350691461298454544) (lf 138001998282800) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826438225983) (lf 8781559988681230073878) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552966797) (lf 954848888546983964) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 981890278997311552) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 8781325793804024987656) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 7453277329477995986980) (lf 3326247) (lf 3326247))) (node (node (lf 117108257235091) (lf 1080969471201902632) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405158271601672216) (lf 119853881786458) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 53332689952801) (lf 8191264170624869285896) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309935) (lf 8781560002974881234992) (lf 3309935) (lf 3309935))) (node (node (lf 8043618172539944263818) (lf 954857685714108460) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 126458200121478) (lf 1130507970141470742) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129856929895) (lf 8560226075896518934540) (lf 62129856929895) (lf 62129856929895)) (lf 864793387331960843))) (node (node (node (lf 9463472261) (lf 810731502521712664) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 8855301948771138011194) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698586323) (lf 1130534361507938372) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 8560081968405024210970) (lf 3547567) (lf 3547567))) (node (node (lf 1187975) (lf 810733701544968220) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 105561572851776) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 6493992579054663139336) (lf 14564368537) (lf 14564368537)) (node (lf 3277113) (lf 7453277330577507614758) (lf 3277113) (lf 3277113))) (node (node (lf 1237015) (lf 963886874261880872) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 1130485978969063432) (lf 4362592303) (lf 4362592303)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (node (lf 3506559) (lf 8781560010671462629438) (lf 3506559) (lf 3506559))) (node (node (lf 1302559) (lf 837768493851426868) (lf 1302559) (lf 1302559)) (node (lf 58829040083011) (lf 1130514567479771162) (lf 58829040083011) (lf 58829040083011)) (node (lf 1958118) (lf 909808493555613716) (lf 1958118) (lf 1958118)) (lf 1080969472745799744))) (node (node (node (lf 1630343) (lf 1008889885857742872) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 1035930175990972474) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510599237829) (lf 1130531064717836382) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293455) (lf 972868784883023904) (lf 3293455) (lf 3293455))) (node (node (lf 9731940489) (lf 981870486714122268) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 7114358856) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 8191102041038283653128) (lf 14832853149) (lf 14832853149)) (node (lf 3211601) (lf 999907980068241446) (lf 3211601) (lf 3211601))) (node (node (lf 1677910025) (lf 1080987063388209192) (lf 1677910025) (lf 1677910025)) (node (lf 12953567408) (lf 1130484879725854732) (lf 12953567408) (lf 12953567408)) (node (lf 135805726941383) (lf 7231817308207136849932) (lf 135805726941383) (lf 135805726941383)) (node (lf 85771235426332) (lf 1071984267951456360) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 999903581552459926) (lf 98962757976116) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535388921869) (lf 138004279394336) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 936831191234117654) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 112159515197516)))) (node (node (node (node (lf 548899) (lf 123154363039840) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8855401024664405458996) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (node (lf 2023639) (lf 7969849206241004863510) (lf 2023639) (lf 2023639))) (node (node (lf 1269899) (lf 8486511163792654336024) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 8486457142587358347328) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631495) (lf 6051207670890045292552) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277089) (lf 6272640672762163413028) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 98964502642728) (lf 12013756563) (lf 12013756563)) (node (lf 974887) (lf 1080980466318524500) (lf 974887) (lf 974887)) (node (lf 105785658223678075989245982) (lf 8560145008904202862600) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408225) (lf 7231979457584931782704) (lf 3408225) (lf 3408225))) (node (node (lf 50029859676187) (lf 837764095804915756) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042054213) (lf 1130496974890811412) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 7453250294686092181516) (lf 58830516477995) (lf 58830516477995)) (lf 837764098019508268))) (node (node (node (lf 1597603) (lf 864774695634141208) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 8855473082258443518004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353681) (lf 1130531061630828592) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884026638398) (lf 855768595756744730) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7527046286980976582794) (lf 85768618180636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 8486511185782886891584) (lf 95119165653132) (lf 95119165653132)) (node (lf 53332287348761) (lf 8559982879317617229832) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260715) (lf 891820489365291044) (lf 3260715) (lf 3260715))) (node (node (lf 99516339658901) (lf 117653516124200) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814629402) (lf 119855224012890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401054597152) (lf 8560226073697495678984) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391859) (lf 7674728344649111994430) (lf 3391859) (lf 3391859))) (node (node (lf 18143888236565) (lf 8265123224305089069100) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120437257) (lf 1130522263792844822) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 7453160227091591118868) (lf 69826572574823) (lf 69826572574823)) (lf 1008908580441292858))) (node (node (node (lf 10000375941) (lf 810731504266543128) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 102263037689914) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134467) (lf 138003609075806) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 7453367395972985421850) (lf 3227913) (lf 3227913))) (node (node (lf 86871083401350) (lf 7084387479601361141788) (lf 86871083401350) (lf 86871083401350)) (node (lf 91882494582086001678942224) (lf 963886874261880904) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232909840411) (lf 7674584199774221926408) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440955) (lf 8781442903887011250214) (lf 3440955) (lf 3440955))) (node (node (lf 711652314142883974) (lf 116555346772008) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 96114251527134608856825886) (lf 1130494775062216712) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616103) (lf 7969660049559096819724) (lf 61029942616103) (lf 61029942616103)) (node (lf 864774700399067160) (lf 936857587298205764) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 6375612447) (lf 7896071253637961613364) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 1130534358689366042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 8560036929110215540756) (lf 62129856913457) (lf 62129856913457)) (lf 117656804573256))) (node (node (node (lf 79790579942186610048679940) (lf 8265060162915189489688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 918839882200711232) (lf 7046766601) (lf 7046766601)) (node (lf 990910679573217476) (lf 5534653800828964536328) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227925) (lf 909823886718533664) (lf 3227925) (lf 3227925))) (node (node (lf 14026940553) (lf 8486466129995403804700) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 126452293746760) (lf 12148170899) (lf 12148170899)) (node (lf 14832804045) (lf 7231889363602151653384) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 8191264187117543702566) (lf 3375445) (lf 3375445))) (node (node (lf 2214797333) (lf 131948912345128) (lf 2214797333) (lf 2214797333)) (node (lf 1581232) (lf 1130493675819008012) (lf 1581232) (lf 1581232)) (node (lf 9076870068535266394278) (lf 747674506507845644) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 105562176487464)) (node (node (lf 53330676293661) (lf 8486421107193269551156) (lf 53330676293661) (lf 53330676293661)) (node (lf 121510062301387) (lf 1130500274499485732) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023603) (lf 6125057705276382412822) (lf 2023603) (lf 2023603)) (lf 1080980467862077524)))) (node (node (node (node (lf 1204357) (lf 131950724382820) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8486484157588052852788) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192783) (lf 138001998233642) (lf 62128917192783) (lf 62128917192783)) (node (lf 2015464) (lf 7453367393773962166294) (lf 2015464) (lf 2015464))) (node (node (lf 42334217805837) (lf 1080947480969642008) (lf 42334217805837) (lf 42334217805837)) (node (lf 3020251173) (lf 963875880085143616) (lf 3020251173) (lf 3020251173)) (node (lf 135804116066455) (lf 7010438362724686807048) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227941) (lf 891803996690628644) (lf 3227941) (lf 3227941))) (node (node (lf 29139004497941) (lf 102261695397928) (lf 29139004497941) (lf 29139004497941)) (node (lf 532533) (lf 1008923972731666518) (lf 532533) (lf 532533)) (node (lf 123160269373654) (lf 8781532959386884407304) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391845) (lf 8191210149419573297200) (lf 3391845) (lf 3391845))) (node (node (lf 50031738740763) (lf 864785694911365164) (lf 50031738740763) (lf 50031738740763)) (node (lf 116561924366530) (lf 1130525562193559572) (lf 116561924366530) (lf 116561924366530)) (node (lf 876589) (lf 7969849200743446724620) (lf 876589) (lf 876589)) (lf 981879282806915079))) (node (node (node (lf 1409359877) (lf 1008889885857480728) (lf 1409359877) (lf 1409359877)) (node (lf 98967590576260) (lf 1080962875072053300) (lf 98967590576260) (lf 98967590576260)) (node (lf 1080987069898653840) (lf 1130514569895690302) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3219847) (lf 6125057707475405668378) (lf 3219847) (lf 3219847))) (node (node (lf 385041) (lf 6862963500321660567580) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 1035933474257403968) (lf 4228259887) (lf 4228259887)) (node (lf 48933972287513) (lf 108860778217480) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 8560199067492894195748) (lf 3244337) (lf 3244337))) (node (node (lf 99516339626117) (lf 7114129448) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 123153758896224) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013431976714764496) (lf 5534689831825006821388) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3187075) (lf 936857586895552574) (lf 3187075) (lf 3187075))) (node (node (lf 1279039888305635348) (lf 1008900881242652716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333810761) (lf 137999044313114) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324303) (lf 7010456383720266088468) (lf 69826438324303) (lf 69826438324303)) (lf 102263910547514))) (node (node (node (lf 13221666949) (lf 8265006119719660945432) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 8265105217603160948794) (lf 2751782921) (lf 2751782921)) (node (lf 8043744303020015894674) (lf 1130522267282505802) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195149) (lf 747687700647411744) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 837755299711893532) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 1008923970718318664) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733373595) (lf 6272640657369000624136) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244351) (lf 8191210143922015158310) (lf 3244351) (lf 3244351))) (node (node (lf 963857191810515078) (lf 117656200593448) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565935583390) (lf 1130511267736879112) (lf 105565935583390) (lf 105565935583390)) (node (lf 13208400242012188368934) (lf 675616912067182604) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 963853892201398296) (lf 936859786455679050) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 4228112407) (lf 8486367063997741006900) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 138000520839200) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192074417) (lf 7453340371076686266388) (lf 132507192074417) (lf 132507192074417)) (lf 131950455947336))) (node (node (node (lf 84122371432581) (lf 8855355973274968883224) (lf 84122371432581) (lf 84122371432581)) (node (lf 58827831877675) (lf 1008911876090298432) (lf 58827831877675) (lf 58827831877675)) (node (lf 1761367) (lf 7453115184498247565320) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 882809985133166624) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 810742494416699432) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 8486457149184428113996) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 8560054936911655288840) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 8560226090190170095654) (lf 3359063) (lf 3359063))) (node (node (lf 48930482233353) (lf 126452293746728) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 909804095509102604) (lf 57731273498697) (lf 57731273498697)) (lf 116557292929064)) (node (node (lf 87046201075363972919820304) (lf 8043735278220454035508) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 121510062301325) (lf 1130525563267301412) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859795) (lf 7010510428015306260502) (lf 1859795) (lf 1859795)) (lf 117656804687958)))) (node (node (node (node (lf 1204359) (lf 9329164394) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1008905279289163828) (lf 55528357437477) (lf 55528357437477)) (node (lf 62128917192777) (lf 1130525563669954602) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 999907978994499606) (lf 2056411) (lf 2056411))) (node (node (lf 95118293082253) (lf 810733698323644444) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702989) (lf 963875881829974080) (lf 3288702989) (lf 3288702989)) (node (lf 9076770979996205891734) (lf 7674521149379438624776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 8191102056431446442020) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 963875879145439272) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532505) (lf 1080981566769725526) (lf 532505) (lf 532505)) (node (lf 122610177982622) (lf 999907978054975496) (lf 122610177982622) (lf 122610177982622)) (node (lf 3457383) (lf 7674755358550294872112) (lf 3457383) (lf 3457383))) (node (node (lf 85232590957989897477251082) (lf 8265060173910305767468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 116561924366468) (lf 1130493676490096662) (lf 116561924366468) (lf 116561924366468)) (node (lf 827469) (lf 8781532961585907662860) (lf 827469) (lf 827469)) (lf 1008905281637974068))) (node (node (node (lf 2483134469) (lf 774702705502683160) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 8043645209526441345082) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107603027) (lf 1130531062570352702) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 7969741122048971030554) (lf 3293443) (lf 3293443))) (node (node (lf 647199) (lf 8043555121041219354652) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 1035933474525855808) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509721) (lf 999873890375434248) (lf 123709622509721) (lf 123709622509721)) (node (lf 3424567) (lf 7453250308979743342630) (lf 3424567) (lf 3424567))) (node (node (lf 7822122132367603810436) (lf 1008918473160097832) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227823600260169882) (lf 8456585316) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709823844560) (lf 6124985642184786214924) (lf 123709823844560) (lf 123709823844560)) (node (lf 3383707) (lf 7674755366246876266558) (lf 3383707) (lf 3383707))) (node (node (lf 120956816408724) (lf 1080958476085968940) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 1130500273828397082) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 738671705165398036) (lf 16108085478) (lf 16108085478)) (lf 1008911876090232843))) (node (node (node (lf 319495) (lf 864774699795087384) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 981886980462428218) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 1130525566220091472) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162383) (lf 882796790993436704) (lf 3162383) (lf 3162383))) (node (node (lf 5435957257) (lf 8265006121918684200988) (lf 5435957257) (lf 5435957257)) (node (lf 131954281685164) (lf 119853881704520) (lf 131954281685164) (lf 131954281685164)) (node (lf 9224371956382669815962) (lf 891803994811580424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162443) (lf 8191237165519779430438) (lf 3162443) (lf 3162443))) (node (node (lf 1677910037) (lf 119855223881768) (lf 1677910037) (lf 1677910037)) (node (lf 4362592305) (lf 1130522262853320712) (lf 4362592305) (lf 4362592305)) (node (lf 135805324288199) (lf 7674521151578461880332) (lf 135805324288199) (lf 135805324288199)) (node (lf 83571944226840) (lf 1044949476047650896) (lf 83571944226840) (lf 83571944226840))) (node (node (lf 14966579355) (lf 918833285130944564) (lf 14966579355) (lf 14966579355)) (node (lf 119860392116362) (lf 138002265882656) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507124957360) (lf 855766396733489174) (lf 132507124957360) (lf 132507124957360)) (lf 1008918476045942860))) (node (node (node (lf 83572078723204) (lf 954846691000483864) (lf 83572078723204) (lf 83572078723204)) (node (lf 90068884532267570048622602) (lf 105561572573248) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 103367511432038939215151126) (lf 666607513789169672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195163) (lf 972881979022753824) (lf 3195163) (lf 3195163))) (node (node (lf 5570256915) (lf 1035922479140667432) (lf 5570256915) (lf 5570256915)) (node (lf 12148162708) (lf 1080976068271964236) (lf 12148162708) (lf 12148162708)) (node (lf 69825498701911) (lf 7453277314084833198088) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490135) (lf 7453277332776530870314) (lf 3490135) (lf 3490135))) (node (node (lf 119307280507029) (lf 810742495758942252) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161600707) (lf 1130525561656688652) (lf 14161600707) (lf 14161600707)) (node (lf 62129453998121) (lf 7453223273088327909388) (lf 62129453998121) (lf 62129453998121)) (lf 123154362794024)) (node (node (lf 2617548835) (lf 954862084163272756) (lf 2617548835) (lf 2617548835)) (node (lf 990904631520952460) (lf 1130500274633703462) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 8191102048734865047574) (lf 2023543) (lf 2023543)) (lf 1008926172627337306))))))
set_option maxRecDepth 524288 in
private def p29816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40de399867695832b2456285b31581249e49289290b52249a5b1c6770e66198a35cc26904d62d8a168c66705a2190632086b8a06b16345d55033810e02245de50318e6e19ca5c5c08d035a06bc054804f17151e5e02e8796a05f017401c80db02c240b603789b3818626cc32546e38c421b8a80dc7250d051b8e1b78354846f1884816415b8c4208dc0ad808d0dc6409c80d82ab205b0844145501ba04e01940ad808d046e188430f82a31846406c1ad81e503ba09046348bcf005e0f7c62e84cf0b122572022c20101120fd41f88c4718ba01141b98010a0570d740f9501b8dc6409c0328bfb02b6406c131900f16c9409e607862106b607841868bb48dc7056c11b828d0c420a941538c231862022415986e3038e07940f08c69176a2fa47fa805d01c2409c60782511ffe40a61ae8354a04f1b8c812c0cd136d408e1b282cca0071cdc34e46e382b608dc153863b8c4220fa319c06100f1056e0ad80cb2011056e5c1823720422fa406a80850c66308c15786e3201203340f281e103ba31a45da8bcf036218ec0ac816102b6408a31dc05d1fea400c31d80c305760904607502397322d9402a8fba8dc7406c01080cf170608dc5f4802b0cda2f3c0d8863318460abc1048c0f0576017c01780d52006021430f81e503c20f7c6348bb518ba3fd407d84cf0dc518de39c867e8c672e0c11b902117d203548018085051a188430f82a105162fec00c802b005e084401f8c0f0cda2f3c0d880990caa18cc33e863706ae07940f083df18d22ed462e80fb099e067231bc66d17f608dc14685f506ba0bf41258b83007e2fa406a9003010a188c5e781c10362026444f865705ee18dc5cc868b027a05640f950218c420ab4158901d8122407280fc2b1203b082c145501b846e1884064835705aa0dba45ec61f11791b8e0ce8275818619fc39c8660846f08dc8068c2301122fa480190090192032c0f281e103ba31a45da8bcf1fea058c3cc80fb04ea035406d80e317062d946318047015a0f841f883f518ba311c2678373033a0f3c34187250dc509d607d805d0112188430f863b018609cc13a8a6b0336297c33e84fd0c661a240fa463b81f6017431d501981120acc1b280e12031269e31089a6a03307cc80bc0c3202b26cc3445013837e40460be807aa01f011c03e4ff98c42187c04781a68f333fe40d8808d17051e5e07d80c30c77197c33086630c6618dc31d86890cfe19dc0fa819d09f2052a336c1dd0c9118be0f9811f0d1609e639c866c846f18bc804861f0f321e5c11b900d184603240f281e103ba31a45da8bcf01f609e47f948bd9f6e314a317c8bd0c5e164c4e0500d8c42402e048828693570fc41ee48bda012188c30f85f30bd2032406581e503c207746348bcf17d2141427e84cf1ff231747db83dd094622f44d581c107e214ea804c62106b5401e35280c30c82199a800c6210c3e4002802c621050d08de8018be8846308c400c8236a007071c310861f0392072c5e78bb5011e400608481aa9fff0b347fec0c31ff71acc4d9c7370cbd18f630f80e5059a1acc319865f0186100c7f94279979e2fa47fc8ff5010e188c310861f099e26cc4c68279117e06740e081bf0cfe1a0c02780ad0c6e18f41f086610dc60f3c061837301c6311c1fa8c629ff306b40d781b117322e0c7fbc04f01513fd630f84091fe7314c7db8c5c9fe31884066835a9fdf18847f6c0c906b526f603289b7841209024d6c061135926c62f48616935b188403e80c9134f03b441fc36f06ad1cf6073807c8d8303b417046498c42187c322c08f035518be360861f136226f41a089b70c5e1cf43a186490c8a1bbc37d8fed094a12f426484c3135a20fc4d38be90c06110423f815b08bd3fb62f48618936f187c4d889bd0bd214144d684bd0c311b0630f89b1137a26dc27e86c118d11c36277846e8d830794386835a8c8f191c3604feb897618627f4c213042a17f20dbc195036d3f9e303847c9fcb08340184fe38c1e3f8626086189fbf18143164fdd825e3f6e17582fe9fb304d417f470d83ca1c3428e4fd789ca1892386c4f7136e0d0431089bd0c0a18b439e86490e1a183c30c84a5098220fc4cd852d0a5607b420c88c11eee2682343c6870de71cd43794fd585fe01541194fd38b023f4630686168e031bbc39f87009f9f160430a4fcd88fa3f2e37786f78e7e1bda7e4c2db019d3f1e30584af1f8b052423f4fc389523f0621e845c9f7f0cf47dec09104160a12089c495091e044a7ddc06101da01e27dcc06100fd3ede049837d07bd3ed61678fb38d3a3ec639b86b2867b188419e4faf83c6125428c4fad8e4a19e27d5c3a50ab2157c2fe420f85d60bf2106c20d041e17f27d4c06707453e9e04983de9f4b183c28b4fa3820e115a7d0c4eb07f93e7e306861a9f3b100c2124f9b805a0de41bd814305f617f27ccc101027d3e5e27584009f2b18845354f938b063e4630686189f1f0184076807c9f1b018403e44a1824a08ac01843d981260f6224dc4a10bda126a7c5c4391f13032428d4f8796b6133c5b04f7b81260ddc7bd4f8580ce0dd41d24f8380c23e06077807c9eff01841d24f7d80c203bc03d4f7b87da0f627bcc5f31eef13cc31247178e761c5a7bac4eb0c493dce2b48f6a9ee31cfc39e4f6f82220692225c449089600c27b6c5ab0b5a030a7b5c211048d) (ReplayFast.packedGroup 6 0xf9c2c68bad0f8a2ed211cd0010f0e2da401a81df176244140ee8ba705822e7406d81c700b6442406186610e7218d432f87370d12192c32a818d05ce0324065861f0c4201bc11c83c7035206b40f9809906ba0a3416e43c7a0022e74065861f005a03d408183df00222e145d583c7036a026a3c3d00103be2ec488281dd174e0b045ce80db038e016c88480c30cbe1cdc344864b03722e1401b816d00de09345cf87871711442604480851746441e1518b68a20b187c20491039756430e7db8ba881770774065805b0c3e188418990c317b2036c0b0806f0c96193439b87390cbe195c88180bb056a0aec6128c13200a0a8c145828d16ee00ac04c81ad0351440e0ee8bd901b6077c61e81c700b6187c61a8fb7186e022c880c409018540ae612831317491e1e0d69001038e2e7c5ce902b0f0d43fe7ca8a44a03b1c243584bef8c422fbc80e8c10a1f743ec5e750eb841643aa87ec06303c612240a850fb8656308a87cc23504160ab2151c08d0c420a8c14350f78bae170a835d06b018543d6105822ea1e7198406150f181b62f4a877cc1106563092876c091046d43ae310809105420a2281dc15d207543a684981f2934f05944d350e78656066a871c05b01a6438a872c0c905b9438e04c807121bf424432c50dd865609ea324c08904f5069e04786230c3e188416e80c901d2069c324810303891b3639d86cca17f40dc34650a58e4a1aba81dc16d17393f8604c8be38d621c2432e4baf81d20a9c16e4b89811a03a415390728c87190c376463f8d620044384863e966f40040ef85c31762189c5da4b1d802e011c0e281a882cb05945ce8177168d05960b481651695269e5d78be302c22d7a44dc0c9019a40ea173c2e71f2a265440fc34106d51f162ec85c28f0f188c0648b3705b90b9e3c38621103e269c1aa8bc10f8a0b9c30f85f50c420c8444d885b163a0bfa4d3c9a706d63fc480481dd03c22e6c18689b717752cde15381c4934f17d417e89a6963b049409781a8934f207c44dc2e70c3e17a419083191096286430c84c10992283451084410a0a434c26987410e071cec381481f903e187c59782e70bea17a431083210632186444d8a350982132417f8b1d0a2e2cdc092812f09f206a45e54787863a0b9a3a4c667018519b65e09001174d0b9e310891712f60b9c1a083451fc10b9e31089170f12188c30f85f50e92269c5db90012156077433681a7173a2e2400b81c50f0e437417f8741121a1cec17386cd065d1e1e3c3883b214a05745a549a78e92269c41d90df2011269e85f87490f0e05640b7817521c640045c38b490092269c03c50e3973642ac5c250e18dfe1c543a346f18e761bc286fc61f12ba25ec31181dd03ca437c5e550bf82c620ec86e87410e761b343108917217e25ea86fc4fd0a0a25944aa84bf0a7143764bd85e90c321304264895521a625923a4c74917b13f861b589248e932f048008621122e25ec85f897b174e187c4ae85e90da21b743a4816310763f7c2828fe112a9436e2b48c34a1b30f7c61b50d78c420a2a7d8c28b18253e561ae90d71f2927063548fb10599265631090d8931f18844c789c1068a265286cca4521af0d0c1a58ac69f2b0d247ca50d585a617242df50d38c0613fc31650d183c20d6a867c30d174d433661b840b188140160479004a19707741ad50c983fa0a22863d00b177943161da803b00e540060ed90008373023c30f86210371430e047861f0c4200d401b8b77172206e608181b9035143060ee9008a17f0ba41a5832ea17b0fd405650bb977a16345e349a78192269a85ccf87169142de16386e2a16b0acc15a8bfca16718841aa50b180923ee2845c409211542be12f8beaa15b039c83450ab820619b27fbc0c901963fda854d0a921562d9c0d78b6aa15706d40d88b86a1532e245db81b316d9429e0708b6ca0ff1cdc354429b853641fc5b950a581ce01e2851c04b1f714286205840700c20fc45bd909f808e1cf284ec61f18323edc60b509b8c3e0f741f883e1213300d404d50978e661a8284ac24904a62d3214dc29b05222fb2849c68d21231ccc327507d8c3e2d6c7db8b58a0a3017c129907c81071884041808701122eec5fe81dd20a14206840805d0c42187c0a5847706aa0d740fc85210a2e302c27c84ff18062cbc7db908f8b1a3012846c61f0816422e60290899f6e300a840c0f501f64202843c6b305a51b2e39f86caa10b153c628508386ee1002840c66d17750fc630f80931f6e0f745bc83f118952b0607080dd16952afe55f8ac10b5e2b1a83fc28f16dd41f601b806ea0f71ce432b4ffd9ffa0b3a83ccfb7178941de625905318bd41d6075907380a202a2809d01320d11a7e044805f0406416c13e869f20e31ce4355506f80be416a836c1c90362030c04d906b8cbe1cdc32a5069811a011c05450678c4229a42d48a66a027018c311901320cb188c02380490385418e2058c488c87030c3218668a0c3198c061505f80be300a82ec1fd0515416e101823ea0b3038c5eb49ab811a187c4d5505781b62f5a82ac15900f5414e30f904ca0a31924827c02b0515413624a851ea097187c205904998523edc6135001811e4002823cfb7189d411607a80fb0cda2ef2821cbc51f6e2f1a820c04b1f190b4616880c2a07f02641668657207b1ce435a503b809201e281cc093019d)) (q (ReplayFast.packedGroup 6 0x21c0e3805b0c46171c2e1854d2276401c15a8ba50bb22e745d6853b0a4e2562803d007047d430e04185b5176244145d08f6d01762e6c04381c700b60aec8618bb50b8e170c2a69103047e1a943848667018644ee06e80df174a17645d6510384a6096c5d290f71765430e0418ba1057616d45d891051eda02ec5cd8087038e016c8618bab099e16345ce80db0186198439c86ab0dc21b5e13e85a307a516d604181e3174216d411e808303c62e842da8253174a096c5d990f701762e6c0f28ba7049a2e7c8758ba306563db404382c1173a036c0e3805b0dae2ed430f85f10bd218841418a670d5615cc39c8fb70cc22eac20580c28daf078c0418ba10b6a094c5d2825b176643dc5da824d173e43ac5d1861f0b1a440a2dac08303c607945d38b9d06c2020c0f18ba11eda02ec5cd808703ca2e9c1608b9d01b6071c02d861f0dae08fc2a685b50b8e2e945da8ba91f6e2eac20580c30cbe198439b87390caa1aac89d8ba30656163414145b59eda02ec5cd8087173a036c5d381c700b60b1c1b689951f662ed42da8abe9edb032c31081fd04060a2c5d146d780b6020c0f181e5174e02ec5cd8ba1173a036c04382c1038e1a9434e87090e6e199c35986d720560db416989950b923db42e18bb48daf078c0418b9d01b602ec5cd8087174207945d382c1038e016c35287090cce030c35087330dae1ab432e861f0be217a489d8ba304060cac1a782830b6e2ed42e385c30bae17642b88bad1f6e100c5d5513b8176078c5cd8087173a036c0658621050e0a8c146910b16d144e630f840b078d44de2c68c12957f0b0c02d80dd0186197c33187370e661acc35082d3047e17242d3854d157d3ece15a85c70b8615342e4823f1f660b4a041c30d010544d61458bd4a26707945ec51318e761cbe39785e6a25f0a3413d512d8bb60b8a041c08317a5447630f862106860d2453150818c3e1884555834b147d020e05d81c70196016c311861f0c42036c0b0911d03ca0c345dd8c0b048e44b41aa912f181e020c5fe828b054643ac0178b7103822fac1ef81b104c6301426788aa8107020c15f80c30cbe198c39b87330d1219dc840512f9816032c31186210b86175c16b85d9181a0a1c603853b04de2ff429388fd122a09dc4b2512d8dc64472895c05b049a00e4037511d861a4472894c5c70b02170a893d0910d6d449607d80872242066a4d9c9b300e93ec6065862103fa080c7d85099828e02ec0f3861f224a30e484c8c33076630d461d84870a66145a892c3b9224a30d42438c3aa13302ec5e080fb010e058406d81c70192016c893814b0ce61cdc32a8689225207d4290843307c20fd484c8b76a253032406581af03622e445bb804f07ea02aa893c0cd08ee448c61a5125819a0ebc61a8c3322470dd41d151218c3e1a0433f87330e7219dc345814b223f07d423b85210a2d44761858c00a23700e4131806ea21700d488551198a9a171a885c1b1013143c661190eb17f5422615e82b3184902ee88581df03ba02ec1858c3c8caf102c6278c69068f15a42e340bd8b1a316205dd10b017607740e380cb00b6187c31080bd21e230045e98161048e06e48448bfd200a0a2c146802b005e082c0d483df17d606b4602808b068e1ce432b809916e20a8c5ff8363056e097c7ff43478cc21a2c061834703e5422605d81b9048e442c5e9816103ba3004878818d05ce071c02d8089057a030c32f87370c964224602858d181e171c2e18c030ab63034037807104da0eec5ff85d9180d06e601a803716e206e45c6508b80b600ec1da8070a11302ec30f9088848f187c84540bda216032c30f862121da091c05e8409081a10147fa909d0b8e170c2b4905d189231445ee8c4b07ba0f7c1f8816107da176401680351886309c0d483b5052206b48715117858a308a88ad0ed0b92177c2b48c17184e2f7461a82bd01ba443e1b182d2848f442c0ee82470616443a889c61f17ea3edc5f9510f8c3e4052123d0ed2216063417381dd048e1634635c30b1825091e88581dd18d6443c12391110ad20c2c61a511186163102123c0cd048e171c1048bfaa21f022c876910b03ba071c88885c7011643b42b48c3517ba443c60b511198822fa4611910f857a40ba635c0cd04820914104910d18a62fec2b0826718d544362b4905d17e6099c628510b817606341739001174243b45d190c3175616348858bb4a187187c861510b8b8e15a45d451098a4e109a841c35d05c541762ae85c6a077417460f4be7881a3fd259bcbe70bae2fa21e3cbdf1f6e2f7211ccbd521d62f4205dc18d05ce077c0ee81c700b6187c11c831301762f6461e8253049a096c11d80db02c230945f88c3f21d6304c04483c706ba2cdc2e18c410b1a405661b8fb718692cde2eb85db188230e420687a78a4e1e1e061901503f10f1e8758c130192032c311861f05c62ebc2eb85db1882163461b83dd21060f7a11cc18d05ce0774800805b0c422e745d380db058208e41b6902b04a60d8c1e387a706961f221e3d001173a07745d3836303be2ec488281c70c42030c7ff865f051a1cdc80286b317460b4c13b85c9166e292211cd00103be2ec488281dd174e0b045ce80db031a0b9c0e380cb00b6187c31091090186197c39b86550f0e2da401a823920762e1408181a9035a026c04c83e1051a0f748028bab1746) (ReplayFast.packedGroup 6 0xd8c88782d104da0a3460682870baa2ff429d8c070656149c520503b81062f4c06d80bb1776021c13381c700b616d460582470186197c39b86e50472170c2e490f70bb23034603869d8a4e0eec213408384ce08e42e3854d0b6a02ec065805b0c42020c34e8bcb17ca021c06d90792076426c61683631f6607f41019042a137170c2e3861f0be217a487b85d90ae2317c7db840318b141e634e82390b6a094c12d8c2d21ee319a81dc1c70186198c39986a101961884803905b2075410e1458c1e8d3b099c11c85c70a9a02ec0e380cb00b6187c31090790d3a2edc06d8bef202a0a2c01781fd07be401c0458bc6a02b40cc5de8203200d2fbe30f840920851a7683c82670472171c2a685c3038e016c30f80870d3a2fbc7fd900708120f1a7fdc0dd01be2f5c2ec8be097df032c31081fd040644d234ec08720f2020c13382390b8e15342e181c70196016c30f85f10bd2188406d8bef0aea15c47db869d03fa002c00182030516427420484cf0186197c33086650e6e1ce4392864b0cfe1c1c03781a1033a0d2c0f6850a8d3b1724803823f080a102434e8c550e6e1764359910f18512fbe06d808720f2020c13382390b8e15342e181c700b62fbc0ff9007080a426c87b85d918c12fbe06d808720f2020c13382390b8617242da81c700b62fbc84d901501860d8c7fd82d2a137171c0658621081230bc1b18fb303fa080c84d50798106094c126825b202b02ec11c90c30b4a170c80a9078a1872efc87b8bcca0f32cdc5eb50158472171c2da8bef185f30bc2ad8c2697df170c2e386230c3e17c42f4862121ee17642b88bf90a7631847db90eb0a4e316c61084cf0f930cac52d408384ce08e42e3854d12b207842da8083038e016c3368bd91f6230f404380db0dae401c129825b184a43dc61f46d78c3e102480a42678472170c4ac81e10b6a020c05d862304ce0b0415a82bb0cda2f6461e8c13184a43dc15185d9187e07045bb853b1872096c36b42678472170c4ac81e10b6a02ec3118bbb17a6300460582bd056e2ff45ff90f7054643ac2ec8c0d03822dc45f5853b180e099c36bc1b10a4e22b211cc95903c208e4287c50f05860b14600450f981e0b046204239a18625640f085b50176071c065805b0c4208e46078bcf17d231046348ff5010e030c32f87370c96143c611828b04162fec0ba912a8a1f02ec5e78087038e016c7fa80c30cc21ce4355867f0192187c195820304f60a343cc819f099e3fca11cd0c312b207842da80bb0c3e08e46058c3d1796143c60f832b0dae102c2b746d78a1e307c10180bb1796021c0e3805b0c3e030c33087390d560a0c2c6856fa08e3162287c0bb1796021c0e380cd0196016c30f8621051600bc0fe820b07be2fdc62c824d0816401c2a683a5189d08e6861895903c2187c11c836d0ade1b5c89d850f17a630046028bff0c4e1f2255fc3631555143e55f850f04a609345f74abf83c20db4065861f0c4207f40ff8fb105162fbc3138bd518321f261b184cf1555143e20681c700b6021c06186650e4a1c1c32f87370d6607841b690070a1e189c3e48abf17be133c88e450f8a9a10340e380cd0196188461b8c3518263094267828b050e00bc14683a9059e11dc2d7850e8f93189c55f83630f92447255fc087081a187c5558abf0f93133c61446d792b207841b6840d0176071c065862117762f045db8bbf177a189c129836305161f240fe8abe8adf25640f0823906da103405d81c701121b5c5dd8bc1176e2efc101825306c62afa11cc40d218602ec30f823905ce2eec2b79079217515be05d81c7019a032c02d862105160a8c875802f03fa2dac5dc8085049a401c2a683a5178908e620690c312b207840e380cd0196016c31080870186197c33287370e4a192c38386d7227615bc5e98bd917be2f5411c8627099e0a2c895850f0056056423b81528adf103486181c700b6021c06186d72276199439287070cbe1cdc325865512b2078405d80cb0c4244f489f86270ade133c60c828705460a348858b7aa27f021c065862118260a1c151828d22162dda2b7d0c3038e032406685f10bd2143c28584770a42149c89f8c1718360e9c21c85db0add44fe05d86230c3e0a8c87581c111e607b40d8912b16dd44f6311861f180230145fe8627099e0a8c0e08b71036223ca89dc0cb0c3e441e31083bf07be00bc84dc28b21391b5e20690c3038e016c04380c30cc21ce437086ab0cbe1cdc32a895903c2032c30f86d71f6e441c20789ab17ba2de40d8909aa20f187c4ac81e1081a071c02d80870186198439c86ab0dc21b5c7db8bdd0b6a2564311853b0196187c0f0840d038e016c04380c30cc21ce435586e10cca1c9436c86d71f6e197c39b86550c4230d4313832b069e29940f7852721351b5e043840d220a30047d88c37099e163436b51058c42189c195858714d53db630f86211eda2f62881c58d14bd430e4ac81e10b6a02ec30f862101b6037406980df176e2f645f28be917ae2db45f082a313562f547b6cbdf065616342678a5e92b316d404180bb038e032c02d862117362e845d880871eda44148618ba3051600bc1058b9f049a25645da82c32206401c06e80d3220e2e92881c0cd0a9a0e945d44959810602ec5cd85b51762032c30f862121862e8c145802f07be2eac2678ba104162e7c12691051eda))) (q (q (ReplayFast.packedGroup 6 0x7e4635858702c202ec04190ed2066016c1418f95000642640384c6b98823fcc2c48f94970b2e145b48b8921b52e4e0d68bdd035e06c45c98b7917123fdc85e8bf2972f020c8768c6b17451e5e0d682390176020c8769033038e171c1a38bdd1752305c61a81b1057a2de45c4910d205e2fca0f3c2390176020c8769033038e016c310912f0cae44ec0f3914102b60afc061865f0e6e1a245cb8797176244945f24797972e020c876912f017644ec0f3914102b60afc11c86572066071c30f84cf22163edc5ef87971755442e05d808321da40cc0e38bdd17521e5e0b08796972f02ec04190ed206608e432b81c700b644bc89d81e72282056c15f80c30cc21ce4355861f035a06548858b97189d442e0ca81ad0176020c87690330472195c0e3805b225e44ec0f3914102b60afc06186630e6619dc33087390d56187c26791431f6e2f7c0d781b1172a2dec5c48ff7051a442a8a1c4cf032606540e386230c422f745d48c4920c606c41f884f90a0a103c29d8a64a28308e4041865700b6170c82e83470d3a17645ee8ba918a21ba4625816104de1ccc1dd913f8c9e01d289dc0830472195c876912f017640cc0e3805b0c3e078489a832b057a030c89d865f0cc21cdc39c86e50cfe1aac34e819b001609ec141828d227e313c6348fb7017944fe05d808321da40cc0e3805b0186199439286d9047203242678ff30c4e0d3c89ec35d05b9195e30f913d17ce313c32b85b0a27b170c1a385d9189e1014625513b835a020c876912f03c244d415e832b017640cc0e3805b0c3e030c32f86610cca1cdc39c87250dca1aac36c869d2276313c6348b9797ca3edc0d781b118b22e5c5bf858d1fee0a3413f513ba26a0af4195861f099e3fcc313834f06c22f747db8f6c9fe7187c7f9469d8472020c2e1905d068e17242ec8c4f17ba314434e8c4aa26b187c61a8c3d1f6e133c61b512fa13a133c60f511f98260afc6204959a26625640b0911f20c544960b0911ba05207ca88bc263205d444e02d8b6902ea2e2488d8b9ea21702ec04190ed206609ec13f820117f616348894b8f97aa06bc5c750db97462da45cf8ff7217b0804897506380b605840a55043810643b405d903b85ce42ec5e743d58b1a0f52812c0bb010643b45de81c700b6078c5d18161224a0d0c0f948f38c3e189c26788f297170af488b499782c24492493c3df18311ae68998be48c7b42443744239847218f43718c248c7b020c11c863d209630c41a38c268c7b020c876823918220af405d8bbf065640cc0e3805b0c3e030c33087390cfe1aac3708c271f6e30a41e38347186216341e6c27f0b460f421e3c2bd0656003400781a1079a0a0a11cc3c70106171c2b4823917b90f1e11c86e317b218f404190ed0dc608e405d862117d22edc5ea836d065629142c683c68c7b08e4371835f17b10f1e30f83c68b633edc62c45ab852609f2123c58d21b108e61b282390106170c371836d048e1ae487685b5017640cc0e3805b0c3e18842d885ab179e308c87d88b9147e291415682691ffe18f41e58c63135631722d5c0bb010643b481981c700b616aa2d8c0bb010643b481981c700b631042d5c5ab04d23ffa2d5c5ab0b622b1a35cc5c305960b2435c892718811ae616482cb0c42244416482cb0b8602ec04190ed124e43ea123c08304721b8c1b690ed0c42091c1b28ac9148e2b1413b834b1825091e04190ed0472170c37185b506da02ec0e3805b06ca40cc31082d11592291c56285b721f6310211cc08321da033412382390dc60db42da86b9136e0aaa4c7d06318a51ae60ba86b892b330f40f18ba68d73172405d808321da40cc0e3805b0c46262c35c895903c6025401a81c117160a444c78bc1174e42640d890e2931f18841b188b9131e0b444cb85b7179d2e2e31180bb012a07040f1808321da071c02d8bbd18262e8c0d88363224a2dbe1a588e29317016c01c825f00de193c39986b7059e443c1478c1292b3020c87680bb038e032402d86b903c625645cf8bf117722dbc5c58bed065644924acd02501051ae64ac8bf68473091c05d808321da40cc0e3805b0b8e41742b485e313160a3481d82b3052205d435c81e518ce08e45bf90431356192c62c87370cae422e32f80c28d73020c82e80690d72262c81d8291051a020c82e85e30b8e15a4845904318a1422e041905d0b8e193c39986b7222941e64d58c36a0870324065805b211601bc6218033217a2de281dc0831feb171c2b490ed182d262e04185c70ad243b460b80830b8e15a412380bb1fea07944c58bc49feb020c2e38569189d262e159808320ba178c876898b055a26ac2e385690b9202ec81981c700b6187c310836d1fea0d8c19582d1147e29141e58c489317188485b836d1fea0d8c4c5834b132d3fd60418fd5a1b6171a45cc3630656262a123c08321da02ec311861f048e1014206840917de3fd484e85c720ba15a42f18c4918a226ac7bd83f103820ab462181b105220ed445c42478b9202ec04190ed2066071c02d86e30b6a09a412349598bea08247ea82308b6b422415b8c1284cf030c7fe865f0e6e1acc8878c13051e2fc2123c0c30cbe1cdc359836505a508e603486b8810702ec0e380cb00b6188c31085b512b2078411c85c30b92099c0418bbb17a630046058247010e036c061865f0e6e1acc81d836d17fe) (ReplayFast.packedGroup 6 0x249e2678b8e8f33133c30f862106561e64010801d00460a2c49346b986b630f205dc087008a18841958c1f012208dc143863f0516302c62c81fd04160b045fb824d01761ae462f40bb80b6037c20180ba971f01143108adf86b630da4cbc42d019d1e662678197010e0114310832b225e024411b8287051607f4105863f0b721ae62e180cf0bb2195e07582b08c7f1884048828b005e187c1ef45b980b631546028bf501be1014160824d0177171c2a69006810717c42f48091046e170c2e385d50ae1011605d804501ba034c06f8083177e2dac5e489ab0f8a410a2d6c5c3068e309c2ec8c4a8b0f30f461c8b77099e41e2041c04501be034c06d808321da187c5ea8b6d17c226ac5ef858717d216342d683410d72133c56f806b12b916b602280db01a62db406f8be113562f7c04190ed17aa161c5f4858d0c3e18845ec85ad06560dcc52f8bdb078a0fd452945ad808a036c0698b6d01be2f844d58bdf010643b45ea858717d2163405b80bb206603345ec8f6d06562f940f18b9d01f616b44db8bd08b5b016c01c82010c7e0a0a2c3c04501b63fec2e14045810602ec30f8045178a3edc1a3904284732ed462080fb06560682022c0450176020c8769033038e016c30f86210b5a07940f189590b7208e42c38fb70cae1e6433f87390cc2030c82e90cd0656298c52f89970b6e2fa23ccc19d033e03ec1958ba68caf020c0f28959017643b481981c700b631ac81280c2847316e42d681e303ca011430f86210cae08e43348fb720ba43341958a6314be16dc888466998a62f744c7840703620fc211cc1ad0cae16e404185ad03ca25640f18045047202ec8769033038e032402d861f0186197c33087370e72192c33f86ab0dc21e643348fb70f2e03ec0d0832b17b230dc84c816107aa00140384797974e2eac36fc3c707a919a661a832b1725195e2d681e503c62e5a2dcc0830b5a07944ac81e321da0d1c60b8587186a0cac3cb45ad808a02ec04190ed2066071c3108669217a25640f0815b057e2f545d1904502c216b40ce867f0e721a2c88d45ad810643b485e866912b2056c15f8bd503c22e8c0b08239213a195c02280bb20660324065805b0c3e18840d68b8f03622dcc5c4804f1fee2fb4055803904c60f84037864b0e6e1b7c1e985ad0b720d5416b8b30a17b19a404182390cae011405d90ed2066071c02d861f0186198439c867f0dc242f40f0815b21ce067400680fb17522e8c7db9112a1cf02ec04190ed2066071c02d80c30cc21ce437080450472187c873910b1f6e443400680fb22270f545d5510d8c3e442c7db823921ce02ec04190ed2066071c02d80c30cc61ccc33b86610e721b840229113173a2f7c0b383d5029611dc88651138c3e3edc0d680bb010643b481981c700b6030c33187330cee198439c86e10cbe1cdc3258045047206c4889906308ee44341ea8b7b1712445c5fa510d819a0dc41d1510b835a08e405d808321da40cc0e38bdd175206c45bc8b89222e2fca873c1ad0176020c8769033038e2f545d181b116e62e2488b8beca17b199439287070cc21ce437086ab0cfe40cc0e380c90c3e42f40cf819d001a436c1958c3518823edc1ea8c36a1b7199439287070cc21ce43708c13213a2f5460f8c23079e189c1f0850b0a42149c2198c1aa17b071c06480cb0c3e06b434e8799217a30d45ec8fb7035e06c461b8b9116ee163402783d307c202aa85ec61f0c420cac5c98a6314be3edc05ec62701791e665f48c410f320cac14681a1001609ea34ec61f18262f5460f8c230c4e142c0f7836b155519a604182390cae02ec8769033038e016c34e91410dda078436d89590cd2030a5cac32b079b16341e383cc83cf2ec42678baa833331a42678ff2808b020c0e3861f03ce07940f1804512b2066481a85871f6e0d1c866832b20ba265c5ca505d976a102c5d5499780b6265a2c3c1e303ca02ec04190ed2066071c02d8bdd1752161c07d8161224140d68768c17068e31aa4acc959057a0afc5c5cc35068e31024acd0ed1826305c1a38b8a833301140f381e303ca02ec04190ed2066071c02d861f0186198439c867f0d56161c7db8347204a06640cd800b01f60a0c81a8bb48333079c02290250cc61ccc33b865f0e6e1a240f284f7038e187c0cc832b12b1409632f87370d12079404190ed182640945ea45879752305c61a80fb21cd01160f381e3032a161c0608797008a2e5689c8be8808b020c8768c6b0182064c0ca81ad047202ec81981c70192033402d81af03620114203840b07e22eac5ca8b7b18922e247fb8bf5051a00e4100827b0d5a1ccc31c86770022418c1b88477074501160d880c1032606543108ff30f322e0c20183cb07820a341538c6314a609fc5fd80450d5a1ccc31c4c6ba13a102c6114797835a08e405d808321da40cc02d85c70b8641741a385d918a22f745d48c1718960eec0d8816117262de43568b890e66443489f458783ce078c0f2808321da1e5c2c38b859716447a2c3c1e703ca078c3cb8195035a08e405d808321da40cc0e380c90196016c30f80c30cbe198433187370e721ccc32586890cfe1aac3708677172e2e4c7db858717d244cc5ef83c70b1a0f4413f83e1012e0a340578b6c8b0f064c0ca81ad03c6079411c80bb010643b481981c70c3e06bc0d88b8502c2418c23b85170a42)) (q (ReplayFast.packedGroup 6 0x249c041cc49182e100c0418c4a94db0adc1608bfe936f01142e581d3010e016c06186630e661a8449386b9a2321ae2493d0530db21ede5fe87b586262e8a36cc5c30b8e156c13385e28d73016c3108c03182e309c048828b04a607f411f45cb8c3e147c28d85878c4617c42f485c30b8e17642eb8571053b121c29f409f8b0e187c8238587013e036c5f2409f8b0e316402286210d72027c2c38c690816021c02d81d3058a030c33087390cfe1aac370829d21da2e5460f43c58506002c0cd429d813e161c634840b010e074c02d82c50186198439c86ab18160a7460f858d0656080c141429d8b0e302c04f8c690816021c0e9805b058a030c1e28c2d04a6172c04882c50c423ff4146828904160a745fb43c58122198439c86350cbe1cdc32a8587010e016c31082a3050e0a2c5bf828d03fa00d40c9cadf01320f140c980108b0f027c02287b7171e1ed436c892701b6034c06f8587204a1b8a493cb8f013e1edc3da86d9124e1b8c89a4927813e2f9c04381d5171e1edc3da86d902b60afc02d80c30cbe1cdc34480450c422e5c4db8ffb008a2e5c30f8fb70c46188483c8926936f01145cb808703aa0afc02d80c30cbe1cdc3448621032a26dc61c8357204a0d7482149b780b6030c32f87370d12187c7db8bda917b169c57946d983aa021c19580650126011436c878f81a2033a36cc2bd04e2187c7db8be7008a016c31080c30cca1c9436c89b7117a189c1a78bd120ce26ac3c782ad14da26441658c26a0cf0d7c6154bd18c42187c7db840f0bc229b42e88c26936f2f9c02d80c30cce1c2439386650e4a1b6403288bd0c4e0d3c1ae89b70a9a09124dbc0650b76172417180e9136e0abc16f47b58f6e01143da80db01ba037c5e89025972e2f823dac7b50c3e1edc7db90250dc630d2812c09f17ce021c0ea8b8f0f6a056c15f805b0186197c39b86890c3e1edc7db80450c4618845cb902520f2419c493cbdd0a76249a833c08703aa0afc02d80c3032a419a83cc61f1f6e011431084fd186a0d5c1ae8bdd02ea07e2833c65f0e6e1a245edc04517b641162938bdca08705d40f94b978126187c5cb5025808a18847fdc35b18712f6e3108c3506ae0d740fb8bdc8f6b027c3db8b8f06562f6c313862114d617a430f8fb70be215cc53485a714da01143c785e10c4e188453585e90c3e3edc2f8857314d2169c53687b50126011431183dd07be033c3c78f6d86ee03a42004c41a2122f4a5edc309181d2e5e0788b9707bd23d62d485af20ce065447a415b82b631025e8cb75135630aa5c7c61f0f6e024c310912f051600bc1ef4adf806a02723dbcbd1013e133c62e80450c422f6c56f8c190c420cac31387b70f6a033c0788b8e97b7027c2678c5d17ce0754043879901ba034c61482a316f52f462678c5501be027c62e8be703aa021c02286210f32306456f8c5d0656189c5c9cc550c46188429d8bdf124f149c53248a1924e09ea3ccc05b0c42024411b828b180a008401781fd04160b0c5fa824d200e15341d28c48832f0c24602409f8c3e065c823809e831f424435640bb8126187c1ef80230f32170a04fc09f032e316405d8087008a170c2ec85d5185a099c6338c1f17260acc13680dd0b8e153402d8c4f068e302c101905b200e1a841e587330d5a0a0a04fc19718b2317c201809f183e2e4c0cb8c59008a18840c786b88b73096c803418f8b8e153420180df010e016c15e80c30cc61ccc3508c4f068e156c60585b918cd027e2e185c9032e317c06f80bb010e011402d8621012208dc143828b18160a34010820b019e2fdc16c824d185a0ac415a8ffd013e063c4504b9383922f925bac0dd01a62dd24c5c29304f5249e2cb8282832f133c022805b0c42065c49385c30b8e17242ec85d50a9a099c3c78c37183230a462d835701ba0acc136835d05a61adc39986a120b630141a38c488f1f187c3c74927832e0114311861f124e024c7db83dd07be008c1bb80cf17261002493c197124d1ebe29387ae8caf01148044197899e02ec022861f032e170c2ec82670cae1dac3c7c09307be008c3cc476b808a170c2ec82670baa18846148b8f18b609b43c7876b019d1e3e61486210f1d195e267909c84cf1884048828b0042195a0cbc26706820114311861f032e09c415e8bd101263edc1ee83df0b8600bc011801b06ee1724067840101a20284074823317e62ea45ee8c2702c2262a5e8c267099e079c624834706263012133c4cf01760114310806304ce170c2ec86570f3230646148b8f019e1e3e0468b7b055a0a443c74b8f985230641a0862101d62f7c1b6899796f60ab445cc29111711e6630f8093132e0f7232bc62101220a1c14580cf0416195a133c06306820754043804500b6188c30f819704e20af43cc80931f6e0f741ef80cf0b86171c017801b06ee03442e48401014203a42f1855d0466312c6018bdd184e101412982668f33133c0ea808700b6315406f84050186198c39986a10b8e153462483470ab6301462d85b984b6416a0cbc4cf03aa021c0cb863f2139065e3108c19012208dc14581fd041616e205dc1970f32011431086b90c420cac05d8c1f0042007414547998f32011430f85c3171e024c1ee83df085a2e5e01180ce8f332e3c049861f07ba188c1ef83770802008c7db8799008a033c5c9c0e9226a42dc6134b8f8f32) (ReplayFast.packedGroup 6 0x316c61083cf07ce0cac5c087ad01d2033a823c257185f016c061865f0e6e192c0398003200d2fe60e9808700b62fe46058c0d07762ff461782bd018540263108091050e310616c80ce985f197c39b86e518812fe600781d3010e016c16080c3200e198412d824d0e72316c5fc867f0d560f1c8758c2096f70f541e78c1307ce0a8c5bb49918c3e3edc61b809f010e016c3118371000a00341b98073033a30cc12681ad17e201645c483fd07351f260e9808700b600141e38073182e09348758bf28b0f0cac5264193881e188c29d809f0c3e18846348be9136e149c3e4409f808a064c04f80d101b6034c5ec8b6d011a2dea04fc0450c42027c41f809f0b0e43b40c9861f186a30947db83470b6a4334617409f808a18841ad82c70b0e26442d680450c3e027c28d83cd0326433480449b38d1207e22c3c6570b0e16940c9861f186a411c7db90cc8b0f187c04f80450a36147c0c9815b0b0e26cc31dc0450c7526ce04f81930c3e011428f851b1322161c2908477010e01a46008c35184a30245ec8fb720a61b6485a8165039230dc5d38c13185e0f2c07d820320c619cc33c87370e4a1a2435781f5032a0a0a4c8c0450c420d6c0c989b31322056c203900992b230ba4c8c0450c420d1c4c849b3808a064c4d9815b080e4024823c50f185f027c30f80450a3e11dc0c9808700b62d8e61a9053090e2e9c61d80fb03a205a40618b63029526ce207809f18d626cc2e185c70bc615d42ad8c2f056a300a4d9c09f032631ac30f8657186a26cc7db8403186d26ce04f861f008a147c0c9808700b6300461a8c2504a6414c2438ba7187607440b483b9136531ae207861f008a146c28f8623053a0f02604cc390a6630ea5fbc62103920d6c5ec4b7d8c3e3e9a5bdcff1019d25d64ba89790b6625f24c8c35b1869064e04f80450326034406d80d316da023446c8bdd17a6414c47ac3131739236603280ce91432f541518b6c8f632df41518c1a878317c42f48bf68327027c022861f0c42064c13882bd06560f041df80931f6e0f7428d87b111420f3461388b707e2411c83b809505223fcc2db82ad132122de207840714a63fca450c0930c3e027c1ef83771f6e310c022851b004609c4043818d0c46188460188d90ae2309c45083f1012a0a441568bdd038206c445b48a184a6080c01d805b075e01cc32587370d52228246cc0930c3e0f747db83bf031a188c2f885e90c423fcc2b9840707e2312c04a84290cd2070446c88f511b5294e60485c28f63187c04f80450782146c290809307be0ddc1ee83e11f6e064c15e81d3010e016c061865f0e6e19543728c4300760f3461387b107e20a4404e47b1875e10821e6c0930c3e0f7c1bb802307ba2e5c06780e91f2d0f060c9832b03a6027c043804500b6187c28f851b08ee14841e08c4900ce414c2438bab18ae03ec0b4814b0ce619dc39b87330d121a040cd8bdf03f206c41b18b7b185202345e843c1813e064c1e6861f008a146c19586210816100c1e083cb14a61ec43d98c6b208e318c21580cea08f16b4163904698d718843d987b1008a41e42b88c6b21330c4c6075079868218847ca836d148941de1a08621184e2f741b6906786c62912823c5c30b8e10a4625855b0bc515c62f885e90b86171c5e885708c2b01d484981f8879b064c15e81d3013e021c022805b0c3e030c33086630e721ccc33f86ab0dc219dc30a83cd1892414c5d5851f01f611dc243814b02d2315a30ac193057a021c0e9805b0186198c39986770cbe1cdc37286b30682027c022904318a22f6c30a83131892414c5d54c518c3e011428d8521068e170c2e38c61184e1574628826d2229410e30f80450a3e11dc02d8c5318d6121c07d814b02d23192630c2c70b5a0d1c2e185c90bae109c1dd8c508c2b187c04f80450a3614840c982bd010e074c02d80c30cc61ccc33b86610e721aac32f87370dca0cac27b85e917b6080c14183c9062631ac6308ffb0b7e17247ce90250a66175430a5025a0ee2eb27fdc05b0a9a401c129825b185d31ae62990531769318602d80c30cbe1cdc372804518d62e3c2dcc05b0b86171c2ec85d70a9a16e46304c6b8c3e011428d85210a3e3e7421085c90772170c632848718a50f3619582bd03a6021c1e64c098b8e15742f14bf78b86171c2b8c5d70ae1064e0c9861f0126441a5cac3bf2139064e04f8045124e2e540c9898f18d6414c048823720ba1a4e189908c83272e5416281d3013e021c022805b0c3e030c33187330cee064c8768c1720a62e8c28f80fb08ee121c0a581691839064e5ca82c503a6027c3da8193013e074c162808700b6030c33187330cee1a4c5edc04500b6187c60190531742147c07d8477090e052c0b48c088d270b1402d80c301220114311861f0c420a1c145828d03fa082c349851f0a36099c14e46938cbe1cdc3598693058a309c5f982530072089c2cc82ce83270244043805b0186027c022862121d60a8c143828b051a00840fe8bd1032631225e8c6230c3e147c28d80cf090e03c429f41938cc21ce431a865f0e6e1954043805b17e62de401c81928f6b01145fe8c1720a61ed25cac09f124e308c0488237181e01145c7cc5320a62b7e1898bb4936f197c39b864b1846024411b8c0f008a1884878912b05160564010802b0626053c5da49279fea01142e58a6d136e)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c39782c89007021c02d809f04a644747ff473b810e016c06186610e721b84355867f081e02f407e85e1013e063430f8621136e1a4c7f98c2321f60f1c403872f94c2106c1e746938c3e17443138b308a1717c42f48c530ae616b211bc40f017a03f42f0809f0c3e30946138c310d26024411b8bff0e4e30b4313872f0a151c9e022861f0a3e1254815450b83a6021c02d82c50186199c38487270cca1c94383809f0c4e142c2dd841f17f11cbe59785a7166103f6022862106b6103c05e8a53008a187c07e81d303a20a7461a86b9a09a2e9a07ec40f01fa02f404380450d7230d460086d9056a304c1018ffb0b8d1ae620780fd013e021c02d82b70186198439c867f0d561ae419581a10016262a35cc0bd081e170c2f1808700b603f415b80c30cc61ccc350858f182e200c033855b075e0e941ba8c148b1f011436c86b881ff172488e82d281fb169405e809f010e011402d861f0c42309461381d31f6e1b646148347182243bc5ff8a6d0406297c5318ffb0186163c2df8a5d0cc2178c30087390aea154433f871b03421cec07f80fd0e5d16b62e885ac900f027c30f86211499200e043805b0186198439c867f0cbe1cdc359864b013e2ff46098253185e01cc2a680010b7e06842e4834305a51e6661b858d16590b2604f808700b6187c31081a114c200040058073059209ea349c61f0c4243bc6188a5f14c619a62d48a608b5b187c5988b2d0b662ca20c9cc25164230c205ec09f008a187c16380bd00ca43b40c98669206a16b45f3869302b6102c1e680f1019e201c2db88028d272f9c04f80450c3e18844db832b0b721eb45e843cd8c3e317c62a83cd0a3519a630f840708062e047f9851b068e0f346244193808a1a4c022862106b6064c05e90ed00ca0b1c04f8087008a016c2d689590186198c39986770cd2295458887988cd330e40ad80f1172e19a2588c61f0c422c423ccc61f1846304c60d862701e21e62590c61f0c420cac3138a6296230cac53187ad0c4e033c0788c628327011434980450c420d6c0c943e58a4e1ffa0c9c0bd00ca027c043804500b6187c4ac80c30cbe198c39b87330d661b9433b819307ca29540ad8c3d186a3edc5e88165186d29568768065013e011430f8621136e147c28d9043079a05a41958a5f0f5a16345e88c4882d311dc02d8c17092a121c5d18c1d01f605a40a549b78c3e18846278c1f18d23edc195910318b10f961a38c51189d064e043805b017a256406186610e721b8432f87370dca43b404f861f136e064c1f249b7817a0d1c8228c6083271994392870709ee02f4876809f0c3e18840c9862714c6142c195852717a91f761f387dc93672cbc479cb2109fe2c42473c61f0c42298c52d84ff14a90f966098c3502b63edc61b858d07ca0f4a349c1d317ed0a760e981d5187902f6022862106b60a7405e8c3901e2027c022861f0f8a056c61a80671f6e19a661b85b1819e059630f8091226e200a05ec29d013e011430f81d3017a16c428f851b0b9614842dc8fb720a6121c82e911d0d2601a48218c650ce605945f48737136516e630f80450a36027c0c68623131e312c4d58f7b0a6607046218669189a0ecc47345b18c3e16e45f38c69081616c459545b98c3e0f042e18fb70bb2317c2048c54817b074c043804500b602f42e5850f0186198c399867717b602f414e81d3010e016c022809f0b96143c061865f0e6e1a24325861f0a36148427b80690626409429985b920a62e744d3911d03f116e65ee8c4d02ee07d489581ad03622fcc5c48b78817b074c14e809f010e011430f85b9017a302c6038c0f0c4e03c44028799900e033a05ec1d3010e0a742dc850f013e187c3108b631f6e26dc3cc832b14be02f453147998c3e3edc03381d3010e011460688f30f324272606cc5f183e03c45bd48f380ce027c022861f0c4e201c067818d0c4603c407487b117c207040d888f297f3187c57049b783a6021c02d80c30cc21ce437086ab0cfe027c30f862118c626dc7f980f10656080c1e383cf0f5a067c13d83e1012e06b414680af17052d8e04f8045165516e602283c10b86019c2ec9009180e306c16082030b71161e2c48a5e853b161c14e8407080631ac7f9429d853a161c043804500b6187c28f8c6b08ee143c5b147c98e721b8214ec587008a0a7420384030b963fca14ec587081e0114311861f0a3e146c2e5850f053a1f225bdc091019d1f2630f80450a3e172c04381d300b6030c33087390dc21aac33f865f0e6e1b94325851b0a42300c62983131752122462683b908420f843e48c491323024c1ee47c9813e021c3e483e707aa2de41518c168b0f103c04f808700b6187c5c08587187a300461a81d500ce3edc61b8bf90a1e056c061865f0cc2198c39b87390e66192c33f86e10cee2dec1b8800d001e26441dc83a3074a30ec23b854d091a401c5d3806d02952fe602285c30b8e175c804854d187e304c1dd82bb208d2e0630f8405080615ba2c3c1d3013e021c02d85870a1e030c33287250e0e0c246058c0f0c4e142c2938bd29657187c2f885e90c42313c62985730c4e2cac5318b2f100a169c1958b312012305a2c3c09f008a187c31083c10b86171c0338fb70b92175c2a6900917f22e046068bfd0776161a5c0c1d3013e021c022805b0c3e188416080c30cc21ce437090470776) (ReplayFast.packedGroup 6 0x1f1400280450c46187c310809f21da2ef405dc08f1ff206ac08188d9015f03a40e2406b800a011430f86211782304c047806a813f027c00280450782171c2e180670a9a156c804909d18362ef45fe8c210116100c04782c107762f440079046813f034c06f87b080d7413c0d5400f83ae07645d890011795001632b80bb008a027c00280dd01a6037c00780af01a2187c0358b7702b602344d58c370b1a2004067406b8c3e011400280d10c42027c05d832b0f5a01aa05dc00501ba415c00280d301b62282057c61f0c4230ac61c8c630f620cac5908a5f0b1a0f32007c045001e1f1400280df01ba02bc612832b0c42027c30f80d116ea0234035c7ab019d003e00280df01a6037404f861f0c4230ac61c87b10656244c002809f0c3e18840358a4c800b02f431d800f017a027c30f862101fa02ec07f80050656297c53185b706da2fa41b18a3e800b003c05d8be7000a187c8668c3d1f6e16e205dc0fd001e0d141338065068e30d42e180450176027c30f862106561dac52f87ad0786033c2168a5084cf0b2407e800f017e0304022805b00d2187c1e386d7180230f461a82530a3e2f6424a848708ee2e9c4d380fb20c619cc33c87370e4a192c351806f20b600ec2a68266878f027c05e82c4868b003c00280bd008a187c61c8a53180e312c7db8c5508120c4c81242c9817a309404f82c586da08e688e908081fb003c00280bd013e187c07e8be701fe063420581930b720db489c8fb702ca30da0c9c61f0add06360ad836d17d205961b1908081ff412c61840fd801e02f40228083182642741df8409124e307a041c63f0db2020a057c2c91855003e05e863b01fa001405e809f010e011402d861f058a03fc87685b50186198439c867f0d561b840c68239032630e40ad8c351f6e30dc0b2858d07aa0f4c006800f07c2067413e81ad051a0a445bb80eb015d064e2da82c5010e187c310832b14be1eb40d0819f068a002c07c80fb035a09ec1468291051e0fc40c98797164216344db90531891064e5cc8b8317f601540c943458c42187c5318a5f0bc219a46314239831a0b14043805b01fa02f407f90ed0b6a030c32f87370d66027c6118c130b6a187c1b4835f04d22a9c55585a905a50636162808700b603f405e80ff21da16d406186610e721aac33f8ff51faa019405e809f010e011430f862106561eb40d0800b04f60a4452980cf01d60d1c5bc40ff858a03f404f808700b6187c07f850f0186197c33086630e6e1ce4399864b0d6619fc35586e10d42063411c8c351802056c7db8253186e416c1ea854d06e6099e7c28c328473027c002850f058a021c30f86210656297c0d0800b04f60a441f88239211e303a11cc2c5010e027c19581a1000203d4310861f0f56298c022805b04a6416c037834502b2053c11c418d800a02f4022818d1872099c609418d800a02f4022818d17fa099c603418d858a03fc287818d078d0d1630f86210b6616bc52f834505a50f1e07f80fd017a027c30f8c230f6a26dc313836d157e2f520c6c09101fa18840c6419381d602a20c6c18d050d03fe16280fd017a021c02d83c72112030c32f87370c9603fc0c98c351802094c1018ffb0b7e3e142ea8c33218a30fa0c9c08700b6030c33087390d5619fc07e80bd013e187c310832b14c61eb40d0819f001606b413d828d05220a3c0c9805b0186197c39b86b304a63fec1a490d481ff0014162808700b602f41e390890186197c39b86b301fa027c6038c3904a6080c7fd80ff0b7d0f1e05e8045078e30d41e7c6d918250f1e16280fd017a027c043805b056e030c32f86630e6e1ccc35986a10b1e2ff412980ff0b850b160e981c917b1064e5b8907517d50636146880281fb03f405e863a81fb001405e8c2b013e021c02d8c2503a6063461882c50186198439c867f0d561b8461380fd032643b436f8c108327027c0228bff0e4e30b40c982c984ce30420c6c0bd013e011430f8621184e03f436c8c1121de161a002c0bd008a187c0028403170222dc32b818d1f6e414c61b823782d230120c6c403013e187c3108c351892024c1ef863f172a0ddc1958c43075e29320b4c313175503f630f9048800b02f4371840f017a03f42f0809f010e011402d861f0c4208dc00290ed170a0f1c0e980c30cc61ccc33b818d0ba21a4c53089b7065605a428f418d81fa00148768b85010e016c04f840f017a178411b83c703a6030c33087390dc21aac33f865f0e6e192c0c6861f0c420b22002c237081e02f407e85e1013e011430f850b000a074c0e886b90539001607e850f046e103c05e85e1013e021c02d8621000a056c60083c70ba216b412980910a9a3ff4803828d2191001607e850f010e016c06186630e6619dc32f87370d6608dc20780bd0bc2027c30f8621000a17443498b3114c20d14169825317b6302a002c72f012203f4287808700b6030c32f87370c96027c20780bd0bc208dc28580671fe6303c129800500e60ee41d78c65188e0dd41d1848d15bd0016043805b0186198439c86e10cfe027c0198005000200d41e7819d10062e0c1f081ad051a02c2397c0fd0a1e021c02d80c30cc61ccc33b86610e721b84355867f0c3e027c20780bd0bc208dc2858fb7008a1cec28f8bdb20861ed424a83130f2d0f1e30f815b186a304c2e88fb70f310b267f98c2321f6)) (q (ReplayFast.packedGroup 6 0x1ae00681e306d601ac11c409d807e41b2006c0050c420034048828b004202741e08b48813b1884006809105160084002809d07822d521e3c0ed03af008404fc01900f9027600680910c420a2c010809d17a20dac04f409d8c420034048828b004243ac1518287051a075c04381d30782263c82f800516b60b6404e43c181da033a16cc0f1019d0a760028b5883af003431080910516008480485c2813b00145a78b5d169a2d0c160803f07ce0364007d06b01390036006800f2076074c0e8829d174e414c61a400f87822f040eb800f05b22e6a1e0c1d303a20a745d382d9a0a60f02006c00d078e0b621e6c00516aa019c30f913500fa01240239065215223c21e3c30903b10b668678c00848f0d2446741d986162e820ccc005169e0c4c5a34193848e2f1a006c00d03b240ec1e3905305b203b40318193186e44d42d8815a8327414c81d8199079a44140c943cd865603b403186210b1a1ecc06741998656414c07680630c3e18840cc87ad019d0f0e634862307850f1e61a8c49065617a42f885730c46187c31083c70a36147c244853f068a314c2c68a67210a300a1e3c32b0c42314c2c68a6b0c4e313a1e1c53b18c6187c310832b1642296c2938be8868b176c2c142d9800a187c3108b5516b62d94195858d14be42e411bd05316b107663e28063000a188c11b82e7178e2d245e48bb701da0f040679053011a076429d8bcb07fa0f2429387de846f1f1400680af20660f042e390530a9a156c11b8c0b18b22f9462f8c6700be080c201826784b2038c80342378f8a188c829853b00c600143108237217244d426780ed065631545ef87af019d08de3e2862320a614ec03180050c3e08dc1958b5518722f6407685270ffe033a11bc7c500c6001430f86210f5a296c47380cf091a03b45af852316b906e662a80e317bd069e61c80e317b103f60028b4b01c62d72006cc1901fa308c2058bfd00be00145a880ed177a018c057903317aa003406180d516e6057604680ce801b00348298c16801b199439287070cc21ce433f8c23081600145a880ed183e133c34e819d001a436a07ec7c5183600145a880ed177a306403186230c3e2f542e580cf0a76307c26783e4815f02bc15e82bb180102be07e8c12813f08e40cb806b899e0c246054045899e08e2002c657000a011430f8621015e2f0404781ab005a436400280af05ce01ac60090ed182616345c5406b800a02bc336806b03962f62035c06b015e3094002866d1782187c310808f008a06ac0818b9102ba027c828864b0e6e19cc32f82b5011603d402d80c30296102423b851f187902be057861f1f6e024c00280450c420d12057c1a7015e43b4133861f0c42023c02281ab031b00ac07fc065048102be0d3806b0a1e0f0c80080af00d6069c28783c3200208dc0d3850f00d60f0c00282e705b206e407f840b079606320dcd005051a022c30f8621011e01140d581031ff206b404f900100b6030c32f87370caa192c05e83c7079a06e45d08b8d013205745b8806f054a42ba1e6c08b00b6030c32f87370d661954146800505ce094c1678fff0b4e447480383c9000607fc189809d173e0a945b443c7974a0c4c5ff42d9a0020b6405e43c3800a01145e78267177e2f1c5e28bbb0116102c1e181d7001e414c5cd43c381ba001402d80c30cbe1cdc32583c306262e6a1e1c25301ba00141e18101170e41440b68bb68787019c048800500b60f0c895806f177200cc01d820b00620dd45e143c3808a019c0ac814e817702ec5da42c9985230442c68c30834f01ac00280450c3e1884164806514a60d1c5e2808f1ff206ac0678103034d0b2603582c9011e40040228ff90c3e18840d5801f020601142e385c3019e069c2f1855b069b300c1898ba8834f188c0d342c9800a2f1c0028045178a1b64123cbbd0b120b9a0d3c0eb038902be0eb81cd1739027e06d80dd17ad01ae00282e7008a187c310809f015e2f040ad808f035600b4123806b015f027c02286230c3e0b2487680af034e099c207809307ba0f7c7b688d885930014022861f0c420b240498fb7068b0f7c5e2802d03550b2604f850f008a02bc16442d9a0020014173858d0f6d0b2600282e7008a016c5e28bcf17762f1c13380670116102c04890eb054640245e88bb916d6003c5e581ff049a034c31390070b4e25f2057c6230c3e18840574267800a40ea0d3c00505ce01145e48bcf172e42ea05ed099176902ee2c68ba2813f001402286230c3e188405e87c5000a0114311861f0c4202ec04f87c5000a076413385c3000a0114032834711b23f245e282d9034d099e2e1809f008a0f040338fc904710766311861f011e02340498b6b07fa1f745e340fd85822ff204fc005008a188c30f8621013e02f60578bc0813f1f1400280450c46187c310809f01772f24057c08f1ff206ac00f8103015e033a04fc005008a188c30f8621013e0d1c05d8bc4813f1f1405e85c30bae171c2a6809f057a09c400282e700b6188c30f862107823edc07e808f011a2eec5e38bcd07fa100c1e4825b0f521f9c1a6901481fb187c3e280bd07823edc03385c30bae171c2a6809f057a0224002804500b615c40078b810186197c39b86e501fa301462d83bb208d03f62eb85c90f8a02f42d2800505ce0f247ce84230776319c2938b36817b036c06f8be0813f) (ReplayFast.packedGroup 6 0x17242e140838c42291c1a58ac880d7188419581b8808b01140068a6d06da01ac0418c0518522f7c02f836301c208dc62c81e302d1020e03580cb001a0db40228621012e078c041828704ce0a9405d83c717ad02ee146823914da074c04382c506c603844ca83cb0b0a303c5fd805f04923ffa041c36d010602ec47a8bd281770d8c4ca80bb0b0a42620ccc61f0c4228fc52284cf0b1a31a2035c00d06da011453681d3010e001430f806b16b630146148c5d17be017c1b180e1033208dc62c8267012a146c160868f0e4a199485080c2846f00145ad806117be31740e980870c46187c3108be70c4e030c5558a490cbe065439b88e30d1241940e081f301ce41520cccbdf000a2d6c030836d03320762035c00d06da0114035827104f6099c11b83c786be2fa42c28994846f29b40e98087000a187c1b180e1046e303c5a7908d0a360b0434787250cca030c02e905f20a62e8211bc0e106c6074c043861f00be2e3c20580c30cbe1cdc34482370582146a11bc005062608dc5a342c18a42039c023806120aa07e213dc00d06da011413d82c10787039c1a6c0471f190b06002861f16ca2d2c85c8b6106c6189c555427b86da188c0e0827b05822f9213dc36304f60b045bf82c983621614470427b8c3e31a45c184cf03622372138c30917fd099e0488621203e0a1a0ccc08d0331065e002862116ca2d445a5858d0656419a041c621059243bc87f4045832e1884048828b041607f40068045180a30a45fa8bdf00be09241b180e11f650116006819701221884143828b041607f40108019051a020c064804503c60b1403e8005169e2d2c560909500be0d8c7d9404581920db4010801914da074c043804500fa00145b0840904f501160228c2c8107024431082870516082c1588021051a09c40418a6d03a6021c133819904f700145a78b4b1582425402f83631ffd099e0028b530333039c0674197801a065c0cc800516b60324066836d17be403c0ec4199832e0324066809703c6099c807819884cf00341b681970b8e170c04b81e30472153453681d3010e188415682670baa1edc19582c504f62f4c45c8b7084f7017c13d905b04aa0c4c5d9427b8406017c35286a10e121ccc33386ad050609ec1e58291214e030a162d02b17fd025e0068309012d065e035819683ef039420280c283b330646148621132d01ae035800d14da074c04380050c3e18841b68309169e2ff45ff8bd300c203bc195836301c21e945228a3f0796133c0618c0b0cbe146c39b85210d1207dc0fc81af036205645c68b71009e01ea05ec6650185025e1608c0a80d702f45fe832b001a2ffc03580610c46187c310836d012e2f4c073804706c628fc26781d918150b0626782c4817b0034035806114da188c30f836d012e039c02380bd03b3146c28f853f097e01ea05ec0e700be074c04380af0656080c0ec86610e7219fc355827b051a41a405e81ad033e066c07d81e683b307646158be118be038488041d98806030c0729058817b039c80940af8c4614ec30f8c1117aa307c60d8363099e149c5504097801a0db4311861f07fa070404b851b0a3e14fc2448266812f0ab4311861f0c4214ec057832b07ba133c4698a5114b628fc4c6809703de2db2057c6230a7630445b98bd5183e306c1f383630a4e2a0a035c005169e01ac5a8409d835a066a035c32b000a188c30f83d30a36147c29f831309122d1a006c621001a032c0e3806b17822f1c5dd808b00be0b0404e903b179e43ac15182870516102c5dc8b6b051a006401f80af001e03545db40af800a2d241f38f83179102765dd82c100be2f1c04581c701960b1c31087c50b8e430c5e4854d0806027487582a305162ee45b581fd049e02f204ecbc70f8a2f2420185c70a9a0b1c8618bbb038e02740718bb6813b0b0402f8259202901ae00680cb000a18840358b55015e027460940bd81b2401a057c06b015e056c0068c01186e0d342c680bd219d069e61c8c370c462ddc1fe81c107ce06c447440bd8192078c1e640af80d600145aa800d019203340658621015e027c14540af80d630dc3e28c39080600342e3854d21ee30fc6008fb100be021c0e380af034e0964803409d878e0a2a035c197001a032c310806b013a0a2c1e38198813b01ac04e80bc8373163487f40bd8c421edc19580bd0b1a3e541b58a4481fb133c59083c2813b0d34043800d0f8a43dc2e185c9013a301462d805f058205a462a81c7019a078c5ef81b918b22e04061865f0e6e1b9488483ad076e311462b8375091a0e8a04ec00d0b8643dc3e280cb0c46188404e83d521d60a8c14383fd05ae07040ec8313173a2ecc5b48b9f01fa06c4127834311450f5604e800d0f8a0324066800504ce0c248078b4e84cf188c31083fd03821edc19580fd0626301c5e983d516e103f63108b9d175a0f545b4409d801a1f1406480cd019618840f1826721d60a8c145801900fa021c0028b4f16862d845ae8b4b01fa2d3402f82c108120f9c04e4267801a078c3e28087015e0f7c1f28c0b0406099a1f2c4cf06d608e2133c05f03c6171c2a690f70f8a071c84d8be518be099c63343df8c4614ec30f862118362f548978c1f0a4e2c941a58a5a87bb18845bf8be518be0f560d883e711a10f4e311853b000a187c31090b916c22d745a5852714b50d3661a8c49069a))) (q (q (ReplayFast.packedGroup 6 0x27604482b700c6338471e8e6301ba074c195836304ee3734080814f02a603240f18eef02ee1ce433f86ab05060664005809c82ef016c330868b0daa030c1a785011dc207e424681771dd909de0b681af04e308dc0f9426781ba41420e6c1cd04930c2476341cd82ca0c240e6407b80c601ea120c241036206bc6a542419aee06cc6e3423981120cac14186b10e1219740c98001013107de15b80e106c60b320c9c08903a60cac0c9819a839b0adc75f8e3d0112074c1958e6301c207dc6c28291036209fc35887090cba1a140e641f786c6038419581d3056e018c073804703ee0a3483481ad046e41540f9423781121a3c34587250e721abc33f83c483ef0adc19580e106c6039c0e9808900c609fc35587390d161ad4166832101fa07cc0d78dcc83cf40f435541d99fc209fa0e6c0990002066a0dcc1b11cc5059604b81648357037403a81a704fa1aac39c86610d161ad406181f5059e148420a85c908723cfa0d3c0dd00de00ec7968075011a0a3405683e107ea3cfc0d383b91e863cd47a08067090e01bc01d91231e59069e0fb84050a4e197c39b86890dca07e4165842483330224046828304fe080414690731d31065e03383a883270a0c0b4d0a50d05027e128809e82cb3b4c05dc30d1c19027e12b8cfe812f0c241858dfa808b0034860800d1fde3fc4310835b008a403406590d70032022c0e381e103ca43ac151828d00fa001404b8b46808b0114006862106b6078405d8164808b0114173800d0c420d6c0f281e10c46187c2f485f30382027c0c98b2f11e242a40cc889b0306127429c88f2813f001485c809e808b0034310835b03c2059402280bb808e26b2022c00d0c420d6c0f0804503ca071c16380bb17762edc5e58bbd20762dac15d8bef2186171c06a825902d102ee311800d0382064c310835b03c205940f283551fde187c05d858d204e1f142e1853b05ae065c4698277117d065e2f485f32152066444d81970306127205dc0bb17a906665f281b116fd065e30f88e704ee26d44d784ff1351064e006862106b607940f081e7099e0c346054165800a2d1c1868b4e82b7012c7dd40fd8092404205dc61f17fa2dcc0d888ab049641045f6409f800a2d2c17386230c3e07045a181b111e1025e0028b49169642e45a68b4301f600fc0d880d50132067432a807f8e6e19f2006c00d012e003403f8061013e032403e409f801a01fc030808f0c46187c3108ff90356040c39e81c4812f40040028b5506162d1a041c02d002e0e7203fc049011e188c30f8621163901ae0258f8e808b017402f8ba0801b00348768193001a43b40328005008a01ac5aa8c37184a304c7ea815b0b1a01fc077807d0092012c023906505560a6c85488c280ff01ac61b800d21da304c0228fd502b616345ec8c2506da178461c85d106ca2b12035c04506da00348768065000a01ac5ad8bdf213e0762035c04506da0034032806b010601fc077809f0656025c03e40af841208ca04fc0ef06da43b40328c1118462f541b1900f17aa188c0e082c916e501fe006804506da01ac8768083015e0cac04b809f00ca01f4311861f0192147c28d853f097e01fa057c5e11822308c5ea8c1b06c617442c28ac4813f02bc07e832b185a2f941b1819881070034022836d00d643b403283470106305c1958f81012f188c30f86210092011c832804d21520ffc46988d707922342041c00d008a294a035d0ed000a2d4c0cb834716b101160068065000a17c42f48045012e01ac5aa808300d630dc00690ed1826025c0ad858d000a2d540768bd900ca403c0d340838176027c2ed856d048600647c1406b80d600145ad8083001902ee076862300fa005400d8047009a2f441d183ff0a2610ca035c00d012e020c035409f81da0dac171406b800a2d9400290ed16a20dac0354097801a0d1c14e808381da01e6032809f0481011600690ed000a01145aa8c37182603b47ea815b0b1a0f3461a4045801a43b4310804517be316460c832b00f23174313836b06c2292203cc00516b603b462c8bdf00ca188c30f85e90c4217cc3e283470a7631545c9852714b6141452b84990946060403c8049008e419485488d4808b0034876804506d6020c5f28c1f06560d840cc4083899e020c1958b2103320d845f440838c3e308c5ea862706c22aaa022c00d21da17a43e2804501da0dac17185d70c2d01160028b5106560f4a006c0451776017c5e3808b001a2f045368bbf05ce18841b68bb7039a0d8c070809720762f3c048840b0186197c39b86b3010602ec7ff910f051a169c14481fd200d020e5e78bbf178217845e485d10105025e5e08bbb05ce025c1e58164812f022c04b80e1039a017c1b1862105a20a34863800516920184148909f16d505a62a69014817700145a480ef049241045dc4045808a30040068c25056a017c043861f17b20724070816902b64334061865f0e6e1a2435980bb06ca094416985c90ba230e47c58521181205e40fc40bb97b207240438c2501c2300402f82b5219a030c32f87370d66056c1b68c37000a2d5430f8c3d099e06e4077904101762fc40ff8365200e0b4c2d38aa6837330f40ad8bd9184a188c30f85e1187214ec29385d1164505a66128bd918020d941288c3502d2080c7d883ce82d3038402f8fb2817700145aa8061049201f40258bf0812f) (ReplayFast.packedGroup 6 0x80c1598dc704ce192c83f829304f919fe0ac85ca8ccb0c7c0d5465d8cba035c3328d768cdf05f433b466d861a388a32ec0c304060acc03986651aee32e4148827d203a1974337866d061a19f66f2867983c219de080814e8cdf35dc120866f1b8d19ce1868d5c8cdf00f404c466d82fa198a332c0c300e632e4332866981ce199e030815c8ccb0784331c30d1bc9195e186864f975618922e5c0470c65030e73180c30b96097474c804b0c9e0564851464f86ca03840e482b30c9e36140d881f30d1641ec83882910132000c13e464f81ce3e3226ec0fb0392195432d807f079a066c0f9820586520d741a940c39cc603841028ce109ba016c07081c9056602241b281750baa3a64028863b1b9a193c146865700763b7406181ad015203ac775863900ea192c3288653097e0f34320866183f2105c16940c382ea0d9407082b303e61a34348864105a61724061865fa12201d2061c0510c72030a32bc05b01c20acc044806f04ee192c3288653035a12fc1e68641015207e416980eb082e3baa327c2b301120b340d586b7000618fe848806e8c7707240d7803704ed18e61dc8eed1dc216ae235850386ea0e72061ceeb01d6030a0c7c201007209f40c7806e840b398c0708073040a13766c281b106ca0a4415980890b56000c0d542f9807e0804103c09917c609f2102ce6301c2072404680e700f605641b28639022a060c0be8eed1bf603ec102828d215a06b40f9868b0c6e140c0ce420581f603841b285d503920acc04482cd03561adc1028207206e13740a5831108f20f1419386bd05f118e67318365008e039c07081c9056637340d781f30d2219041668635851a42b40dfc1bf0159140e070836503e61a3481b806100ba052c80c85030c633bbc30ac1e5019d179e14681ad21591756044828f040206aa2e5c26919c10de61bd83790bf916fe1fb86248b73080417b827d044a136c3564239853208e22dbc1b30b5916d624c852a8b630b4c2ce82cc8b5b03e40c9417780b605da0d5c2b3035508e615e82388b57021481f400f810a003a2d3c05f200d16960338faa8b1f015c7cd4589809218ca2c3c1cb205d128609984a083270af40c945858112437215bc2b7221d15c604290e280fb019c03e456f80ce0b622b6c1cb20c5144e00290b88a1f00147c3406f80b601ba038c05b00e101d602d80748337021c0cd428181120a0213ec08904f90676043819c8343021c0d04099810a02621e8c08b07a1067e043819e847f017c11f414b80ba052a04dc08501350a0e044828281fb018c07e450b8e6a1c72283c7350df5137e39a86be80231ccc00844dd8e661b1226dc7330d2d1366399866e897f1cdc84543a78e6e0e9a24ec6dd0da1126638a8712885b1c5437f44158e561c7a1e2c73f07890fc639f871887cb1b6c39443df8db61c2a1eec6db0dd90f6e38486c887ab1c2434d43d38e4a1c1a1e7c7250d8d0f36392868e87531ce41d443cb8e721a521e3c7310bcd0f1639685e6802318e400843a98c6a00421d3c631002109de06d805b04ed05b602d81c901ba05b41298037035e09da0ccc1c903310e963078fea874703bc21c40b1811a02c2056c08d01590db60328f7286c7024c1ed424380ca090a122c06504890a2e048828a850b0244142428981220a2219cc62106710d3e30f84da868f187c26e433f8c3e136219dc0670749053e031814e82ab018c0aa415780c6055a040c061010102ae04680aa81530234054415380c6054a0a8c06302a10cde310833e85a3188419d42cf8c420cda165c08f1edd069604781a48347023c0d141a9811e06a2164c61f09bd0b1603383a6808b0efc02242c1800a41f2151c60d1f9d0a6e1be8fa8850f03bc820427f80ca3daa13dc00516c109260028b5e83cf00145ad41d9800a2d5a0e6c00516a5069e0028b44813b00145aa407b808e039c319407382ca02747698f111c963c0415a8087040639ec07080731b2a0a441288365035501ce7888e7b01c2392c0e48f010406021c15a805f011a01ec6858253039a375c027807302b205fc7a0836503560a340bb8f3f01d6069c054864f035a1ccc34681f28357270413e40738202013c12980e104060ad402f8063029e054c06481e31e8601cc1468ff7035a05d407081ab0c9e1ccc34681f50a4a0762039c25304060ad402f827d0d3e1ab42a687330c9e3cd47c2848d1e5a01cc7a041cd81c2080c04382b502da073203dc08d1e2239ec0708e4b03923c041018087056a039c023807b02b205f46eb8365035e07cc34787250d5e09f41469069015a06fe27981be80f7011c073807a83b33d042468f34839b414432587370d5216aa04ec1cd013a092415b81d91c7a32ac6b48e431c66094c0428291040609f40f381f683b30c240ec4277a1d201ba0ecc087056e3afc6708e631b0a0cac06e81b1006a0a440ec409d813a09220ccc08701f206bc0cd409d813a0c2475f41778a520ee430a40c387ea10d204ec1cd02ca02741848159056e338471e8e6301ba074c195836304ee37340bf8eed018603240f18eef0a4a07e434782370e4a06b43578198818709a415b80dd03a60cac1b1805b011205dc141800b000601bc325864f0e6e1ccc32f867d0da61a3406181a1069e07e426685070a42146c777417784d21aac39c86b5052607da04ec309013901ce01d83b300e5)) (q (ReplayFast.packedGroup 6 0x13941fc894907123b721fac32b03a6066a04bc0731d7e03b404b85091b0a38f473181c9036216e41fa43238cb2196c26c83cd023e0c8c0f945b981aa00fc14a826505f2026477882bf0cb63bcc1e685d7210607ca2d8c2bd06560d8413845ab8d2e066a284c07309b703b41a643a986a2033a060c2ff0469025e71e8ebf1cc6025c6c2807301820fd214bc0270ece04bc11a40c181aa06c40e48201007e0a5404c86590cb6136c1e68225062e07ca04bc0731c7a3afc73180971da6301402383a9018202dc0718eeb052e0b661fb8624852f30142848e99008e03b46e680430c6a16e20fdc1e505b1030660285091d3202340e480ed00c203040fd8297040203e402182f7035619ac338807f07aa066413982248a13011c076847b97120f7e1538f77015907ee060808d039203b403081fb052f37340be81831bf63bb407d86a90c6107ee02182970b71030604681c901da01840d681af215a2e246e6828d1d3205f40c182011bf63bb407d81fb018218c407d81c908f614940a586750cf641c41ef8281032a14220fdc27d0d5a40dc0a5847b0c61030e09f8145020a0bf204bc2bd06560d8404b8d85036203541384097875216ac04b8047065603e40cc81fb03261a0474c81fd0006136406145ab835e025e6e6817d012d09c60e4827087eb01ac74c43a981da172a0fdc201057a03e402181930bce16e2061c11f054e0bd4117407380e6030c0fd81591cde05bc0bc81631ba63c84703810103c205442468f1c83f7030c7228eff1d8e0aec03981fb19fe027c1868e0703c239bc0e480db0752364401a81b100de1ae413b43a981b607240f082bb0d2a03ac78f86b50d7a374c790810102fe053a14fc10102ad07ee0618ec71dfe0aec7228e6f03f609641258f251d4e012c1438f1f1f1a3ee40738d9103620ea414f8f1c8753038c0e4808700be12fc34481f5061a14a470381811e410a7e2038f270ab6171a0fdc0c31cde01847638eff00e60c3470381e103f6034406a815d1b2107ee7638e45061a381c73781c9010e0aec02f83a902fa374c0d783f51b2206f40fd829f1f1907ee0c08f2101de3c7c4528529075607d478d8f1d0d120dd425f81fb1f510fd60f0866887533b1c722830d1c0e078473781c9010e0aec02f807b1b2206c414f863301de3c7c78e83a903f6125424684bf1e463c84344852503e90ea60a8802d1f510de683d868a853f01240258dd31d4e06cc17c41fb880a3c7424a8f228357010c17b811e818701cc0d581fb01850a4e67981751cd90a4602a846b04cf0de41ce41fb82b239b40b781631ba219e4701416d802e18ca061c0c3035609447218e6d03920d940fd8cf302da363c0bbc035036209da0b6c05f056a021c12880e103920d941868e0302da37440bb8f0900a6099a0bbc10102ee3c2c0bf90fd1e1a10143d3426781c203ac13381ad03e609dc348803b0c823c0c16683f50d05099e07580a901560a341fa82cd1e061adc01d863e83f739b472181fb1c8639b407082b504a20d940e481b103e61a44320829f059907ee6c782b504a20d941868e030392038403d817d1ba206bc0f986910c8216c20f4c3751f51048e04d85a30131014e043805f0066013c028805300de37447528f030c9a03e40ff82f704f20f2c1d48123071208a20dfc099023e136432c41ab8186022410181bf0522035c0d582510cc906ae0618203037e0a4406b808903d209440d583651c6507a60618203056a06fc148827d0d5e0f3406b86a5039206c41b281f2837f030c1498d6904a206fc0ac865d02ea01ec65541bf81860a4c1288d690406022403986d301c20d942ea81ab1c720a3402885ab038e02fc0e58ddd037e32ac13386c901d6394c0fd81ad03d202c433b83e102fe39541dc80750c7a1082364cbc70d9107ee080814f02fe395429483b903f6424c03a42678b56071c10182b51b76099c36cc64b20fe1b5e14186d586520d6a0dfc5d51c72014407381bf0cc305f431941bf811206ac14690ad0baa38e402880e7037d16ae070825106ca175471c8051040602240d5828d178e1b5465586d71b761b4406480eb1ca619840bb806f1caa00ec72785ab1ca11b5e07082b500be00dc13382770c96194432981ad097e0f3432080a903f20b4c07584171ca51b56046806101ce0c346ee81e1019d1b4e719829381861a94128836501c2080c044829303551b4602786c981521b1e0dd86248d8b0ee42948075212607d2330c0e101120ad402f866085f30a5417c4207806a034c10346bf89de11c2061ce3d01863afa35ac0370c760d7406f82bb0d6a01ba1fbc0eb03760fdc05546618c96194432984bf0d3a0f34320835d0cc11af60bb83b906ba1ad403a46b986ba1ad634e864a8d6300bc1cd465d8cba38ca355c20d04651aa6292847b03ea42fc0a5449d856a153c2e78fb5047d0f1e24e83c68d4b030c128865c8d430dd40cb469f850e35fa341c28d015919760618203056601cc32e80dd0d0635dc148803504fa1ab4848867d00dd1a76101907f0d370a0c34bc32906a51a0e32e80730d0619f60b88dc702b2059c33e46838cba03740618203056601cc341830d1bca078434b80eb1d1619dc0bf8e8d077201d4325907f05060ca441f4697861a379434ac08d0d27078403180ce8d1f12540ab468583c2053a0b4c19b02d20a0a341c65d0186) (ReplayFast.packedGroup 6 0x67c04b40bb812a025c15d808900be01cc05d80e901e206440ae8d951cf63cfc01a81b104ae0c3408f86c500de38346eb8f410c9604040bf90fd097e10147a1409b806a0ebc1f5807121be026a0aec2bb04060cac1418257024102ee04a809704ae06440398097012a0aec101808900be02ec09082830656365401a806f0c9619343289003097e41ec1e6906f1cf606c404d81f507c214842098f3f086e17642ed8f470a9e3d12090c2bb0d5a424484b806f20de00ec01a854d1b323e146d040bb80e6025c04a82bb02ba048473d811f0176375a08fc0f90c7600dc0d7806f0c9a09e418b811e82bb0aec101832b03260a0c0d686ad1712424484b912b00de41bc01d854d1d623e147594121851a0a9c0c78eaa817700143684095812e01cc05d809519560484186815d1bb9074e0f0835882bb0784076806101fa033c6dd8e33011a35a40de81b50ecd0486125806b1c71025604a80c901da03a40788c77197234940d8830d193a072415d812106ba1a740e98689080a07d468c8d270a42125428e412185761b5413840958576080c044805f012a0c3464e806303c232e40e4829704b234a40ae8c77036204840f9835d05ba0b8c14685d70bb609f46958d2520e2101c879412181121a2c3449071024212fa14bc09519720aec1868c9d03c2018c0ae8c7703620be40678ccd002a0a5c189423989da1892090c27d051a0b842eb85db1a56101c69240958576048404a823907460be41c480fd064607240358e5886470aec17c806b0576022402f8e591b96096407c803d1d6e0c8c04c828d05c20b742eb85db06ba3ae475a81f3080e405a26cc0fd082306f4458438983c201841c443a383c20254337824084730aec11c82f907450fd603080cf07bf00547c643a380d609ca14bc767052e06f2139c30d1be508e60d88662846f0c346d74121824208e411b823903c201841398389819e0c4c0be81bd0ecd0c4e012868484ef0d741ac427381fa090211cc1e10ccd04860908672846f092c0358d7e8243023411380610576080c044805f02420c346f280cf046e1d2405e901d079a0a0c0f98329205108de0f28e25081a1014713866d0bb20e8c21a84eb0c9d048602382270576080c044805f035a04840558667051a079413e907121e60c345d58e25080a16fc3364227839207446f241d38576080c044805f0e92407434d40bb812e0aec101808900be01cc05d80ed01d203c46558d0b197231dc0c88d25065606c411b81690506089c0fa800120e219548798413013502ee04b80bb033f0c24725419b879e1a6205dc097040601cc05d819b033e08e4685419f85760be40cf806b1d55067e15d82f9040616dc18981d304e605f40ad85b11cb1066e04a81b1048232e473d831301fa379205dc0970576080c044805f0336064405d8d0b18ee32e41958313011a08dc1418c9d03ea1abc8388063203643cc0cf84fb1a4e078c06740bb817636542d88d768177025c0398047017619840c883091cf6011c15d82031bae03e413b863504f909de35686af09b20f340d581f31d560d745d740bb861202ea139c5b11b8d074e2d88de4833701cc04b82bb0406022402f81910336342c63b832b011a0a0c83890f30626327403180cf03c6349c202840d1a4a1f14695419b8336011c1848e7b035e375c0dcc6610175066e6ca824100920c4c3308d5c8323074c0e48e7a824306b485680a91972013c0d78c82812f01cc71e8ebf012e33840c88d85006a06e4731827302420afc779819b01e23bac13b82990ae109de1dd83af1de23b747708375040f156c19d419b857e3bcc069803507be0fd2090c0731c7a3afc04b8ce1032236140908e6304e607240dc80d3006a016c04382f91d32081c06480f11dd6066c038864b0c9a194425f907b079a026c20981f48337034c01a8389075e373476e8ee101f201641ba819b073619541f0809a840f3afc0398e3d012e33840c88d85024206e40698e63039200d402d8087040e192c3268651097e41ec1e6809b03ea0f84290841308663baa103c273039206e4069803500b6021c1fa8ef305ba0a3410380990016195432d807f097e0f340ce840d03ea13347778ee10a4207947d784dd1bf509ce0e481b901a600d402d808706ba09dc0f9868d0d160f341378263212241ec31b8ef11d3201c404c809b051a104405e82bf04e63bcc0cc85d71b9a0b841c480f11dd510461f084111dd603c42ed843487eb01c417185d70bb23bc41dd8eea87bf193483d82990131066e03f85aa8243025c67081911b0a034c01a8ebf1c7a01cc76982bd0656066c17c82271d3219543258099013601c414681211b9a0e2477580f11cc644f4138438980aa0ebc31c8edc8243089c33580f90b6e047c09081fd05ea0e2c11780591db9066e71e8191037236120c8c09719c2301403980e90322098c74c8b8900a20f7a0c8c07301d2023404b8ce11c7a301475f8e6301b606440c98ed3033600e401b8e991b9a1b1c5c4419b81b6072413b806f06ba192c328903100fe0f340fa86931bf603ec2b6819b033a13e41948eef03ca0d4a140c4ef0c49064e113864b00de00040018192844f0cac15e807f20fe0fd400582828323036c074805b010e06b40d78b891b9a3a640278201007202a4055806f051a192c326907f07960a04113819503220e9c602862509de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19967eb84328cc70e3c76d46618b321f5232ecef5061a38a232dc1ff058608fa32cc4f108dd195e0268fb88cab158423d464f9fd203fa326c4cf034104f6082801905da04f231fc0c7018a0ddc02b80308c7b16542c98afe8c771884312463989da14ea31ac4fd09a118c626386188bcf17ec17e45d58b1a3b3a2e5c30b1d25143608c850c8b7316e46af83e31ab516e61f383e91c3116de708830d1dad16c60658093011e17b428e82c88b5b032c2d5c35b06d5162625e82268a8b023404785448ae336fc0d88d3c8acf032c049856386b600322a2c4ed0381143621e84ab08bd142630581490956046423f8fcb08bd13ee01a806e89b313642cc8593103913664098591102d126e26c849b1b8606cc6b844d989b238ba1edc3db0ca51376035836e89b7393473f81b11b2d13666db81b51ac9126e0d781b11a8912660d98d788433253449e838d1259085e10b82190bf911ee1048242849b022c20484be844b09340ff8224888704cc18144378c0218aa217c2a10827082c14444118822340c12b8ecc882309ac128826919d10f1e03183c687ef016413343c780ce126a1d3c5690485026686f809881f703dc07d8d388747043c322439f994e163464e43978ba20b4a1c4c1db0212055a1c0c48705890d4e0ee833506a50dfe19a8288815b03a4056437989e6029c0e2434d869a0dba1b8c4c90c390d360fd853e8657207c16c4323861637f2189c43d094e117a16cc43d05b10be624c874685b3129c869845f0de61d0a14cc4ed0a710a5e09782fe852717bc17f428389d2189213ec4e908dd051608181a28283051400b814084f3187c13bc4e70c4909ce223846e84e3130c0fa424186fa0cea11bc39700360e7a113c60f0c3107d6271844708e107ce175833c8373187c31241ab8de61b3a0cfc6f109fe0676387852a8333103c295419385ae0dba0c8c2eb059d063e21780ce82d30cd4865415d8116102c25f4123802e08ba090c4e5068d047e0f98379013102ee4c88fa706ee3e5a04bc4ed0389011e02380aa80ff076c08481a280e7043c17581a280a703b40268f8c8087053c0ab848903150046118823305da0bfa002c073000a0044149815901da39b40b785891ba1004600281590022010c02980db012e059c1848de50cf239ea029c043002200140ac8053017601fc65c40bb8086034400281590b11014e02980d102b2020205bc4770a19010e0218005016e0014008804302ea0c2473d40b782ea19f205acf59080a3d5a059c5630ace17f204bc17102ea371a021c011000a05640218cb900a601fe03f811e812b13c4312407f82c619e464e4053997205bc641404380e603b4008800502b216240218e3302de36ea021c15902b603b415d867f0482010c17c8dcb02de3962021cd4b02de35da008c005002233840ba8e62806f0e041bf85fc802301cc002815901da16240028dcd02de398a002c053000a004467980db1cd900460028053016602d405b809700e639b400880e31e1203546c7804718320b62008ce6d1c86017c6e8806b01f206bc75281ff008602ec335807f20060e9c0cc819d0886092c0ff823f0a8a0ba4184830f078e0cb2002c053012a036c7198053012a034c06d8d7700a6025406f80db000a004402782d91d1500460298095012e004404680db01a21a4c331401180a6025406d8097040602cc05a80b700be01cc73d8dc7065603e401b828302d21ab40d6909700222e241b88e59049a41bc2a6833b1d09025602980951956048c6b480d51c6502560298097012a05740c8812100920344330818e832305740c881e7009e32e407182d91a49064602780d10cc2013c33180e30cda0fdc32b415d82ba04840688241032213640c741918322064c06a824b0d3d064e12582871cb106460c880d501c636920c8cd7701b23a2a0c7c67301aa198a0aec0d1011a048c18686931939048e068834c812b014c04b80950612048a090cc7701aa32e204ac09700a6025408f80d1009e0c240dc4095812e080c02980b3016e01cc04a81210612375c07c806b1d56092c101805f008606ac3359003074e41bc1b8854d1efe3cd2091cd9501aa39ea090cd0b0b5a320a04ac3090129047e1848d0a812b375c0d78e7a80a7025c0398095023e048412b818f00a6363c01a806f0c9a41ec091405382ba374460c86c700a5063e72181ad00a606446c7405382ba374412b8e43183203a40298b89015202ac752828d03fe00e4895864d07960c341128e0305ea0404140814282bb390c12b830d1c06078473682770c75047e04a809700e633cc08f8cf301da063c0c980fd02b9064e7218d8f082206460d88e6c831f136c679415d861a380a08fc24b023d048604a809706123c0208fc06b1d4902ee07c81aa812b025c03980950176047c0908d6904ae05720bbc0f12259057601a82bb040601bc325907f053209f2090c11f01d2023418686931bb9047e12b811f0392071c15d8203024235dc01a86d900dd048608f80e9011a1a4c113411f84ae047c0ae80c904060aec09086d682bb080c15d812104fa0a0c19490d1051a19cc331913d02ed047e12b808d01d20aec0ae864b0d26080c83f827d051a0a0c1948651079a0014331818f023e08da0c7c0e9009e02a40d681f306ba0d4c3638ff682bb095c89580e9000a01bc019847b011a1a4c13940bb8176) (ReplayFast.packedGroup 6 0x26e42d18afc8e6716542c98597134103ae07580aa8bbf171c2ef4731944e1cbe2cf89f08e5b18342b9472b8c2215ca394c4ef0c751c9e00d82348e4b2bc42cc8ae68e3f18042d786288e3b0d6419c47198b5216cc57647158c1a03fc2b94713823a046c41546df896a1b7a380c03105e6114622885fc8c6b18d4380845c8e1714142db470987de1892383c69903111bfe08e83128df70e3c7e146f39f5215ca21bc5af086d1bb625984a714e51b8625984a713c51b7e25984a710c906e627281b8872f0e5c513859114510e5e2cc85931465010e0f1804281cb03941cb46dd81c2408a24ec25509391b6e20786968c9b0754326422580720892284c43d0a11026e06c809a8b0b0af42c242b781c20ada2d8c60f0b61158e1a48fde80fb03b403e44bb8c420334011861f1f4e158a222c4bb0889159e31085668db30bac19c469982aa0a7c0c541f7851e07da31ec63d0d32166c2cc8afc8d3318f459e859f160518f62c8863c89331a6424c8e3482e719cc650815f190905ae339816b02e631f236bc0f10a791b5636a88bd15dd1b562d785a915d51b4e07682e287230cf41508fbe81cf0e441c7892a813300d404c404781ce011a368c049020205f409f46c9841608ca007c0d9080e003a111c5490061088619e835a8133034c04c806e843f05d406d806e843b088c10e88b50442230210ec21d043e231a111c89d115e088c44f46c79fd2090a357c0ed01011ab627981c48d4b13bc23a469f887e117229ac5350c49047e06a811e8d3306d40d78d6a8d2f1a5c1d783b51ebd1a5e7a783bb1ea90e66011801309ca119c1cc469585860aec783464380ce01846888d1b075a3482212c643084919fe2fd85ef094519f61d88d108cf719ec7a883bd1ea919ee1d983b51ec519d610185a683cf0aec8374045808a079a330cd2507d231e228dce1508c30c3476d41d983b219840ec867d08c2131c33d44618cfe11840ec851b00ce019401180130cea0c743de87bb083e1f1c2c087c3073a1f0411e86628ceb19fc230867d094a146c3a5877f0eee130434c87810ef21e0c1c7843d0cea3f9a33fc1d90f720c743ba467b8e9e0c743a54661863e0c843b741d98d2e19f428d806700c20764263875b0ea210643a984ef0d9107660ec84618c2e1a5433f41d98a361a5c03280610046004c1ce866103b21d5435687510ebe1d8c1c78cdd0b0219ea0ecc6970d3e045428d867d0cc211840118013073a0334033806109821a942c087d70fde205420c838f0fc6076431284e50a323d4a352c67d09821a5c34f81150cc2118425286af10221fdc35287ec8d5f198435787d7032616843c846af8d3e19f426081150a3619840118013073a019c03080210d5e1fbc0c9877704661e4c10f8eaf075e332a357c67d094a1abc1c784630dde1bdc0c986c70b421e54367c43d1fcd1b1e2d0879a88c319f4252875b0fa61fac404880d09820e3c2c087f5101610f47f38fcb08c1198628d86610d6b16644044661883e1982357c80d10361fec352c43d1fce3f2c189469f80c6018434f81850d2e1d2c12b86a48d5b1d2c03380650046004c3a883af073a095c76d46a58a36019c032802300261d441d7839d1db51a7e34b806300c21a7c0c287508d3f1a5c03380610046004c34f8755073a1d7c1c78d108d3f19f426080cd00ce018428e8d1e8d07018c03086828d2f19f428d806700c61abc34b86a5075e05c40b38dad08d6385234bc06500c60184356867d0d5e12ec34b86c70f9d1a5e33e86af09761a7c28d86b5083e1b1c34b46c9853a1892363c1490d8d1a5e3fd85810d2d1b1e33e84bb019a018c030851d19451ad6033806300c21fd40a48c9a8d5f1abc35a806700c60184362c30d19351af61868c988d33160434c46b99932058c65a46b58a361a941d7802300260e740b3806700c63852357c6af00ce019403181671bf11abe032806100c61ab6648816319611aa6011801307391a9619087748d3f185c34a806700c6018468f81671c3d1a7630786168d331dd420f878a893f1a64307849e888b183c222469b8d36129c25987ce8d371f4c25487f48d331a6c24f84450d311a6e3ad849f0ea211142598754893f127c34d87f509721f3a34dc4af09621f4a24fc75b0ea212b43ab444580ce018c222849e8d331a6425b84b50fa51a663f584b90f991a5e3bc823d0ff11a56066860f0a391a2e405823d0efd19ee33d874a8a37146c33ec67f019a089c28e466b82d6323228dc67d0a3619aa341c6730d0605bc342c16318f91a0e031867300c21a06646815f18fd19ce0ba817102ce36a228dc0cd0ce6146a332c61f018e1992339c61f018e1994334466b8cd6018413d867d018e19cc03180610d0119ae33e81590996183c30b8683018e19a421c85db06de19ac12b806300c2328c0b18cbe8d070194031806119ce059c6ff46819c52059c696467d8cfa0334260851d0cff019c03280631c3e0c34773462d8b6a18b233ec4a50eb61d9433f836b068219f233fc75b0eca12943a783490cfb3f7c2dac5b50e8d19ee11e876085bb0a8416e46759f961172339c281086519c627186248cdf04fc181466d8cda1d2c18c874c8cdb0c6c19087688cd7008c009839d00ce1dfc3ba87770f021dbc1c781f11d0519a603180610cd2327c0b18cba8cd305d40b38de68ccf019c032857b1dd1)) (q (ReplayFast.packedGroup 6 0x2a7a340c59f133119ce33986850d011cce1d68f5c8e17132426085168d2f0064017839c838704e427881c2887f10fc08c845e89331264427401d803a00a43a9833a8b6307cc2d645718aea1a5a00ec01d11550cde2b88db285a335b471581b31b7d007606582d10122023c2ba83590c2e17bc30785b1066e09bc065851f004a055c1ac801d018a20743b9878d0eda1df43bd83430e150b462d680cb0aea024404782d10e66088245ec1b31add22ae1ef88aa916f18740c182938526185a2d8c093011e17b445b85b09173147445bc4e1068d0f7e06283de873f0e7c64948b599ae163467541f38122023c0f948ab8ea6009c2ba824319be032c048808f0c2e17bc11083091a11202e0b18cb6824300b4229812110160cfa452c0a705ae40847bb42af855e03a405548938b4223da41ec5a110791eee89382d2843b06d410e46df8dbe1eec44948a18c9e15ca44ec0ff04260bf244dc48705351ac600c86b0911b0bb417e47fb83be1fea445c05b00ba326a444c1d103923232166c81304be0b32338c61f0ce1179621e860321a613fc25385e48fdb1fb41bb800c910b015c23748839f8210f47e6447589e211d243cc1b5035e358a432cac30696290a431c86304d6099412c8e9090c7218c125825d1d99218e75482511d41214e42981b3035e35ca429cd67036a38c2415c82b1a7d213e6a78dbd0362372241fcdb903623712415cdb50362370240fc02d02ad2076067802701fd204e01c88129037058c0ba81791941205e12980028abb15741214815899a0692166d1270599204e12f806e902300d40384809802e2022406c2e9065d202e0ef81a28d0b05bc3398684901300b41cd47f381da0dba3f5c3091bdd190e18686428fa703bc0404767863a0c644e945238a461d9a3dec21101fd05b6080889b029d05560aa8153019205b22dec40d0b791e8e08081528847100c211479f8e660bf23cec7c50062049417f475b8bde0bf22abc4150e8913462688319063a2772192c0ef0a6610ca13bc23d0aad050e3cf827703b21dfc331879d0732050c3ad83250ef1050e25d801f0026050a13bc68304ed1e7e13b866303b213fc18d87a284ef07643b283990f3e12ec00f80130efe050e263827702851e7e3b2806300c206123b2c6630eb607621ccc6190c1e198c1cc879d03b213fc3d1464386163b421ccc60f0cc607643b286130efe198c35a868b00ce0e6433286970c851dfe33187bd09fe13f43f94765819a018418d87070eb71d9427f87568d6b1f3c27f87d88d1712ec312466786160c246ff46638efe019c032832106321d6c3cf8fe30fa6198c2f7860d1fb2202c34587eb0cce1a6c3098ee48cc70c843ad86b50fa6019c03280230026185c31885810fd60e74345866310111ad635a880c901f079431d835a81cb0ae407244bd8c1e12f205ac4f7016904c6278813084e7138c13940038d4619440378003047d201e16a80ce897b12f430d468785de0bfa0dbc43f0232117c34381b68a5b07bc29645dd8b8e1772402c28b055d200e27e8fde900319ec68e435f86be3c541b28e7e818f031c21941cda16e0732228c61108a11ffe047809106791ff609781c48ff7079419c47f9839a42dc00647f5819210ca3f7c1db0212053a091c02b0245001e0a58007097d02d620480b48fdb2df400647e788ea1f7e2fd82fe8fbb032428f47d7925a0b6449947d592320d0c49447cd81920d5a3e3c12900611f1617682ef00611f0e0f181888f830d241a589108a5f106429747bd901e201427c87fc8f071fc425387fc8dc31b843c189f486c304bc181435f86be0d8473847938686214a36fc7931116141444244af8dbe12ba3ddc88d09f222223dcc7b906be0d9474047b99e2e0d8473947b3869628ea26fc4df0e851046208826f04d6096466c4705820a041c2fe44d1921e0c5c49440bb81763e821e4c60b08820f2428287b30e0a13423dbc0c906b11ed62f786188f6714142208fc48f63105437e47af899218623d6c4f108e11eae2d089808f530c2c7ef47a78c2217f4111c54704451e9602c839b0f3700bc11945e5a1c211fa269c5e509a51e660b7852c8d5b18143058b168147028c35647979fa6285a2cec59d0b22165c2c989ba8f2b13f427f8b12826304c426384708f2713f427f88828ec70c5c3b14791862e24823c1c4ad13c112be3c18acf095e218a25bc4b715ae12ac433478b8c1611fa25bc4a9096e22123c1c4ad097221e20cfc4b3033e3f0a0b9c6170c3a183c265416b82d605ca3c0c43908011dd620e841f13bd1dbe175813905fd1dae3b58a1d09f228423b5c4ff09fa28123b4d0d3146d0b46047809105a1148e2918f4b0a523a02291c5250a4639f23b3ce7f1e92149c7a642f185e20bcc01841c3811e02340e1476386360c644174761863224823a9c5751fa118d621f86348e0b141c382459d8ea616742cc89b88ea72cf42d089be8ea30d24869474f809e03a4054474d850a0cf21d8c3b707623d3a3a5c4e3088e016402a847488bb12cc1c7845c8c5316cc30086288e932cfc2cf8b048b2b164c2ca8b008e7f0464427453789d614da39ec4ff0c510b961728609078915462a185b30aa11cee2168603087a11f627f847c8e731bdc185847e8e6f1304307861a8e6b26242d08a268a6f10a429b47338bde185a2d1c7330b4616842cf89a28b47) (ReplayFast.packedGroup 6 0x34ec36e840f000601e40a8848d092a353c6a8853d02f210143ae87590f0d02e669d80030a4e14a42ae8d5080eb2d9c05c8075032d02e601782428167018c42f402581660094014801d1aa6081c6a440b380ca1ba2012c30d1a7e01e45b380250a3a35242b48075891e090a012c079031e19242e240039a92000c0868d44800702cc69b805d00062d9c0d080751a7e02e469c81d1031a021c2e890f30c6e15ac2b280f5005a005c00f8025005601e41ad832905e21c0414284551f6e147c21340b9821e044414240758166217a001c075000631b400f802500f2033c07780071a9a10146a840759a7602cc0b18d36800702cc69b807502ce000a03ac1a1005601e407f8d3f04b6094c6a98d430ab60ffc6aa400383aa02e405f81a10a9a02cc69b818d01ea00b403a8fa908ee052c7d680031a7e15a42b08d551aa60afc05e41d5805a03d405f80b31a6e192c81888c1029506860598d370056090c374410d816622fa05ec3bd1a9d02ce69d80b31aaa14640848d390392121c69f805f021234e4043818d004a007c03c80cf01a202f480d810d1a9615bc6a280f5005a0d6c19485330341044e2af8196821b02cc6aa840b004a007c03c80cf01a215bc6a284871a7e017c0848d39010e042c0c680f51a920434089835b1aa20ca40ea82750c9904360598d5508160efc012801f00f2033c068856f1a8a121c69f81091a7204340c680f50dca22e46a840b3821a042c5b385c701663522372c05f010e075405e901b06b60ca4326468f9f4e0d8c272834e8ba3007c01280790f1d15be24383091a7d14ce2668fa68a33042c084802d081a35446a481131f51121e086810b00562d9c1218d49050b15942b585fc831b063414244279aa219346a54285803e009401580791a7e0b0c15a82bb1aaa350c6a082851882170a210c1cb1a750ffe203840b1a9a35246a580930add0fd63db8d4480fb01e41e0801500f90fa607883df80f20fd21dbc07907be0f021c0c6e91a6d0dfe03c80ce864b001c6a4428f851e0dfa003c079000e006c1ba837d076e354c07080ef1efa0c941ff818681c3006c03e8d43042234ec070837d1a96022c1ba8d47005a01e46a683fb07d2100c1c08d4f0a520eac21087cb0dca12fc0e5868f1a6d0e061088d3b01c20e0433a855b0ac2355469f85d100be12fc1b28251210d0ede003837d06ea351c0148079076e35341fd83e9075a0f046a1826b12550ede07783b71a6e0ffe24a8864876f001c1ba807906fa0c94077801b0c66051c0c34325890e14cc192851909ca0ffa003cd3b06763ea423b8487092a353c69b88c71a7e15a42b08d551aa6007415c8007076e3532003c407000d0ae603c82b9119d0ede6a9801d00f203bc46c40078396017436e85290b9a0edc0038426919f0f046a1424f849e095469e806b1a85231e7d4849510bd230623b8fa88dbb038c69d458584160a84142407980f2161469b407980f234fc0f083091a89161603c86e8842f085c14542b3819210e2147c2b3051e1b7215ec2b911a103ee10f8d3a80f303ec03c8c6c81f734ec0ba81d701f634ec06d805b03c635440ed8d3903c2351446081c7019201bc3258653212241fc32080ff0f7a07f41048d411a7a07dc15e85851a861034202828d05c235542ec8d4c83af00e44de8d3c81f703fc06480191f1a34ec69b8c6d1182036c0b081d71aaa03fc1048d3d007201bc3259031119e071c0ee88c701f6052a0ebc8c103ad01e60648078918303fc00c80c91f1a161a44dc26b1a85161e63680ff0412230215fc40d081635246a8889b1a95075e06480ff0f7a08246a08d3d01120afc467858703ae31b2468c5cf05a5233e1858d448b0f079469d85871aa1231e3248477005e065c6a442cd857e355432482cc918707840ab48c184c634f245fc30b1a6d1d363a68f7e8c9315a46a442cd861a34fc6a48243005e0cea102c2b3051e0b341028648917322e428f46e9861a34fa005c00b047d001e37486e5206e001a455c56106750f0603083c0857b022415e9060910340e46a548659f521d3600d8f8c8ceb071c0e581c91a6e34e40c08489021205422aecd4f030243f2108c2b3056a0ae46a08d3f1aaa08442ae45a782b20aa61b281f8842b082469e81d704272d9c01782150426169c108821b01de03b46a182a9042235041478d4f1a9a34ec294802f16ce3ea419d848f0ac214f46a9826111f9169e2498fa8893b022433a437f96f63502004c0e1039e0022144c0e11a75080e69d81cb1a6e12541c440098b9e153c12a82030112021c0048d411a72127419a828d2015080e15a805f0b4e3ff40fe8203051a35041bf828906621d3242fc30d1a6d097e12f8d3c909f0b4c413c3651a75208602a813e903b16842cf89a48f9321941a18a688f270d244324493891612142fe448f891e124c7f4466b8f26217a0bdc17b197a059c6f4417b82f619aa3c6c34b14811df638988808dcf05d40b38de087d31b9c6ed83e91a991b9e1f583e31a950f461f184230b1a1b9c3e483d088470f8c211477b905a20cc08e88208b0f10342c3477386ee0e72333c6671d4209bc661466784c6099467445b78cce16da3b6c33d03ba0b3a39fc82711d6046c46447138e261cfc46641f18eda07ae0f581f103da228a0f5c92103d622b23b6c837105e07bc4104753821e068a342ca590686))) (q (q (ReplayFast.packedGroup 6 0x80c51084ad13d508667f1884a842b182c13b4213898611c2108c4ed069a0daa101c203072d08267e5848084071cc4101842909d618e431282079196188430f82e7138e065450c42038b123f4c5068203098627fc21e89eb094a13dc5168fe70df21bc437d8a268407080c51342058af608f477442038b3e27c427584290a7d01d603a8f5c8403187c223874b0d5507f62a185b30aa507de25784b715a221ec2588b0683cf1ed417e41d7898618720eac2e92261041687c823081f7041407d41c183820714855862483a31d04366870309a60cba0d1c1a30352077c19f41bb9a2a0f9c689418d8b72385a073c0e7031a25020d2c035007e010466441a1806e3ea20c7c019005604fa0c6c21901ce0e2c49a417b80ae099a073c0e7043105e639f817902320474424417990fa045c4fe4169880213947d383fa82c30a84025842f1fb643d20aec0dd043e0d943dd415186860d2c53f414b82060692075c04f01d504461778152821b13bc3a484ef0b29041612c866681f7199c12b824b19a503d62f4862481e700ac00b823281cb33042938d3281c31f1418040bd872a1a9205bc4e90a7d02ae27c8b1e810f2c8c3ca8b3080f301e46f58167197d01e60ba8163194501d61d78d1c80bb03c421c405b903605ea012c1e50a39002e116813b0601002617e8303020a013c0dd80ab09de04fa003c66b06920d2c428400387f63edc27284008003038469f805d1a6e000416687bd1a81000600080751a86001c6368253010e34fa000c003000e01d400480f3004a352c69d8d4900ba34dc636805b1a7e0004325903120060a6c12084770a9a002c2b6402580ba34dc20584090049000669d805b1a7e017469b800718da058403a80091a863524068806f016e00046a38f8503d2153423b88171f5a15b202dc05d1a6e001c636816100ea350c0018d490012034402d8d3d041219541d38d531aaa0afc05e8d4f0d6e0ef432f405b80ba34dc0038c6d02c201d46a1800901a201e4409864b0ca641fc32080e51a8207dc02d8d4481cb194c32080751a86352400480d104fe0db42b08d551aa6173c15e82b706ba0fd2043c0751a86000c0038c6d010e097a03ac00300ba34dc00480f11a9a1ba46a48405080e35446aa856900e902f600480d1104e0af2012cd55004a3542043c209000e31b412180871a8609b46a986551a91021e03c83ff0c923552001c0e11a7e000c00385868007017469b800718da059c02e8d370842000a02dc2010409000e05e80e11a7e000c00480d1000e31b402d81d72059000e001807916ce022404580871a82352c69c83350c8a135c31240e180ba217a05bc00718da00ec05b40bd9a8a22fc02ec00300f2053c05e80071a9212340c540098012354c6a4805d1a7e02fe2b0824480bb001c63682571a92019c03c8881017e350402e8d4900ce00246a98079019e1e142ad8d550b1a1e2205fcd4900ce01e45bd40b987da10d205bc00701f631b2059c5d705c501762a68d4900f2017203ec3d50ca5017603380cf00520cea004c00900ca02cc69f4009803a0dfa003cd4907be002402e8d3d000e02e469f4007800e354c03e8d4307be03bc6a685d300ba34f41308d3b016e1bac32082b71a8a0a2415a82d306ba1eda02ec009000e354c03e8d4307be03bc6a685d308f634fc15a8255016e1bac320805c816f00240038d5300fa350c1ef80ef1a9a174c14480bf067500260038d530012355403e8d4307be03bc6a685d30512007403080030a9a15a469f82b504aa02dc35b86bb212e0f7411f81fd03fe34f40258031017f0dd41be8d471a960eb421140b78012355403e8d43000e354c2b48d3f04aa0ad41ef80ef1a9a174c02e4009800e354c004854d0a9e34fc05b847b1a7902de0038d53001235242a78d3f0a9a02dc05cc213048502de004854d0e9a3522004cd49000e354c004889b0012001c6a9801d00f203b446c824f1a7d00260048d3f042a03fa004c0071aa6007415c8d3b017e35440e780091a8a02dc6a182890b9e02e415b40b7817e35440048d450c4e34ec0e7840d000e354c00e82b900c201e40768b7b1a82079c24e86a30d4e1b741e983e51a9a16ec2de85c90b1a10e46a58521016e0a6a004c40d000e354c00e8d3b00f2002446740bf9a7602fc0e482031a7102fe0038d53003a0ae41db8d430512173c02e80b980be001c6a9801d00c2000c35b86b3212e057411f865b1a9607f469e837d009600c202ec289109d001e05f8d4d0dba34ec05c8d37039601741db8d430422001c6aa8d490ab6081c120801b01c2352c7dc8d51049a149c34485a6800f352405f8d4d080e0edc6a182110dba34ec05c8d37039601740b18365000e3544293810d0d221a2432084bf01ca02241288d410f7a34fa05fcd49017203bc7c6801b11560e0205cc0bd0172353c2468d48817302e46a680bd01de02fc6a880f5050e34f469d806100f205e429283e91a86097408686910c820a3a086c289055102fe69d8325091202fa07acd3b039e354433a8325017f05e46a740b9817a34ec05c81cf1aa212546a440b981720edc6a140bd800601e40ab40b98172084469d86dd081e000c03c8d4906ca02f40ac8181000e354429e840502ae34ec5b3836502b207e43448211058e125c24880bf097e017c3278d3e817f022404387bf1a8234e40b48366817b) (ReplayFast.packedGroup 6 0x17bc243c5c30ae5108e2a4842288ef0e842b9412b88720fea05ec2ed025602f419b447583ca0d6a0e2c1c5015b0a9c056447186d6118638381e103110a6617582991fb511563c987c8889720ac43c88bd1c59051612981dd028a0bfa071c0e30849111e0df836b03ca128a222c2fd060604dc19b4021866e008417f443f85fa0bfc079882083330bb40cc443b803602a221ac02d06fd068e0d181f4875b15c468883ad1a35109e19b842382560bfa210c7c10c55103e4bd8965122e22c40ca895c881b17d411c41c580a201540e241fb86d614e40fd853e8817032417044079062063449543ff8a2214ea1fac02f07d7006c1194347830e06240248f82816f131405b41a3888e138c0d18103068d0fa6064851c87cf07bc45443e387ae00c2095c13b02550f5e4428470878f051c2f2412b825600c214cc1d905f907462278396832b0d2c40184fd032a0742063c1b9018d097e0978303032609d40c54211836e13f42828ad682871514108829880c3050c030415184be054451c425f8686097a1dec46905fd0ede01b85a4875324d42cc8938831b06340b3801f803e19841f183eb18ed0e9e2c989368733078425142618bee17ec1304199831e0c02009c01303310846009821081c3004c07042238026088a1cbc0130f4d0e56009880686ff004c3ce436d80260ea219bc0130f890cbe009861483f7004c0fd423580263f220ecc0130941033e00980ce8063004c01841bb8026112a0d5c59f10c1050e2c9859915e1033614d8572818f1684340406784d23372032c5a112fd018e0ca843f03562032030cae90b222b9a011c3930e19008600981370f8d007e0dd8c72802700840098303003e079c261839706d9008600f83970cd9007e0ec84f700260edc17e83bd0285004e1cc8023002616243ab83210ef1004e11a802307320dfc0338063003e004c33181d909ee019406686a900c2183c25183bd08760bfc08a813f018e0e9c010832f078e117c19b8163072a1d7a1e3c75506421dda19bc37f0de21c3c1ca852f0fc10cbe11a8399003e008c03280cd0026076427b86a900c20ef417f813f09763dda010c013065e00840c98232818f12ec7bb80c680c307640338061099601d4332877e819b11141eb83370ead01960ec84f70cc6008c03380630f9e183c251844d0fa213f43ec402380c60194030805b00ca008c23b84c30cc607641eb83370d69019623b83990eca008c25d82828047019423b802280cb08d41978399019a0f9c1b582eb06b5008e0ec866309fe1dfc35a86650fe2019c032802300260e7440c83a7071e11821ccc39703b2198c7f1877f073213fc40c859f03721f921cccfe3072e07643bf87f70b3e06e43ed437f894a0dfc33181d909ee0f1c1cc83e9059a1e0c27f869b0fd10fa6252849e86ff129430c85ef06fe19b41f3c2ff0d1613a41b643e582ce37ba1efcca502ea37b2142c2850fd637c219bc06300c2016c341846b066e019c0308669074e0ebc40543dd82ce058c66043d789760a040634395872a167c3f143a780ce018c0308e15074e386a0a1c32f019a050c10785aa87ab098c12b8e9e87a7092c66843bd80ce018c33f42358026008411a434d84d20d321dbc1431fc619b21d3c3af19350e5e264837e872b16642cd87e0870304e43ef847486ff018c030818886db12ec00f8013047204fa1abc6431c150d361288ce2867f0944663433780c6018419ac6e70d710cce18583091c0109fe13f8ed8865f0334033806500c60d64194c6431c160c246fc42bf857e3d7a192c05900210bc6035818485a33b0412b8cf6859b3f642f78630858f165c4cd42bf8db6348215ec33705a206d40d78d60851f1dac1478a128117032c0f9835681130224042808b1b1d06ce01e81b2831b16e40c68d5d07d6388a15cc4df06290ade131821e8553222465481cb1915094e0ee83330ea5091e123825311b50a3e5118505140d0a2627e84f915b50a1618685ca84ff0c3470942779fb60d5213ac04b002106fe0f0836b21c906ce07c81b3037d09b60168b7c84c306842b9425f8692293a12dc7130efa23b408b8a0284ab01642814247848e094e1a18b6e849f034c27d407b80f6195c3e98400848309042b142178216230a0d4c5ef0bea17ec10b41a383460d1a087c10f035109361268afb08322c92126c4ff08322be20fec60103f90866254873a8427180c39e412187ae0482101c4e9042503d627580f482fb034c408416d82fa05b20f6c60d0de506de56a8ae109fe2b720ccc0551fc901d603a819907660eac68d41999e9e0ee4688407580ea3d42098c4ff0c59029e39880a713fe06dc7bc813103d9029e4f58a27036e13cc10c820314420e3c2d08989014e09e450c8a350d3e18d427e86f1077e1c3c0cc83fc842b15ec10a41b783da232c10c8203144206dc4ec8fe3141a28d427f875104830be4296423f8afa182c2a0823d0aa906de1cb8a27036e086611f8219141906de0db81ed83da24320dbcfd3145a06dc1018a211fc628344f58607146a13fc2cf89f10e5227fc103c38f110507b6190884a836f3f4c51681b70c0228d20dbc72f13d6271c1018a2103da27fc1c781b710963f8c506888309fe28d20f6c241040e0a020dbc2031442090446581ed040e06dc7eb8a18843308644f542418e6a229439842198406288425c8218847f)) (q (ReplayFast.packedGroup 6 0x121a083c003045a041c1758fdb027e040c2924145912a167c43a4107800605140078583137a08b4247836f1712041c339882910fe20ec44a844b071e095c35e410780060514247800f099604fc016810706b6170c0f281ed1f521a3c2f88f750a6a067414cc83b031a250a0cec5870642007c43a400380060c0c08a800f033a1324133c36b0682134a0cec36b0682003c2648115094a0c4c2cc819d1665052e3cd839c8007003c39280030aa60e741ba814b001e132430b89bd0bde0bfc08a836b06820c4c24f857f07b634820a5c0030aa6003c2c18237073a00bc0168233053206e40a585f505f60a2c17882ac82970e741bb84c90c1a099c173870b0a1e26cc13d40038596003c26486170bde0bfc08a836b06de0d045c4814b09a60afc001863c859716742c183cb0533183411686211fb607cc175812506d60a6411185fd06de0d4422982cb07210f2e4de84c907fe187c311836b0dc60f2c5c48045080310044c843ff8b0626f411683ff085e13ec1b74503899e26ca27dc2ff05de0bc61b588c305e110be17d81be87ff18341ff82ff0bf2121a1ffc12506d60d6c2e185030196088a1e5c2b306b505ce230817306cd0b466c68d990b1a367a108c30300921fcc7c641bf8abe06820b9c189037e1c1a007c1ff001e08441b7861d0c2e17a42f782fd02e60bfc02a813f020614d47e885c10722185c2f782fd085e3f4417f8055027e00b40cb817308f6187425281ff06d60d6c07a83ff073a0f6415f83c9045308a427d421186ba07fc00786170bde0bf417f8055022a3f4423d85c102b214441b5836f06822e240a5821105a20f2c35087730b0a13ec29685331a4617344ba44fb8a5a09642b543cb858a0afa168c5c10a3215bc69a825919d508461a08055022a170417a821107963ef416843db84de095c77443cb85ea0a84168c2d10d420e741bb852f045200d42ad42d1857e0a6c114854f07b60c9a114c26f04ae0b4477e858d1de108462e085190ade09bc12b8efc829710c4159835b02960e420ffc42309ba1532007c00f0b050696134826304ae3a4201fc26304ae395c6bd8e9b1d2a38dc0d8809a807300e40cd83770ad606940ff824b064e1b0c1e58229007e15120d2cccd19aa1634662419b98ea337c0d28ccb03fe092c114819b064d00e604383770422156c01a80391ab20c346bd40878b0e156c01a80390a91003e007808707a7170c1e944d98b0e039c373855a87a70c0c061801b05fa17e42f785f50bf60a221e4c93b125e24c449583c910610a2632781ec810f170c00782fd06d60cc428880868423098c12b8ea31d1e163474c408785fa17bc2fc85fb0bea228414d864f04a6083c23a82c9010d06de10881b705122b92043c591010e13ec1ea83d30ad5003e007836e87d70bfc020c5f50c49003e2c180410b86003a10bc59310e1003e1b589bd07d6003c26c82ff042e19cc2c8886c89b308b43068619099604fc01681ed0be23dd431e43eb887e17e417683eb03d9003e30686190996003c17f85f5042e3dd4339859110ee02be2cf8896801f0a84116828d0c1a26f45c482fb027e137c0168103073a003c14d8559008a1c12007c60d0c32132c39685f10c4a14d47ba84e107b2003c2c380cc80830dac1b783f9026604942c18041018a0b5411180af046600bc2e181ec8083170c1b783f9024a160c17d8040819b164427d404185c208b430689bd008217c40668044808318340d0872d09b2088a007c88b18ea0aa42b1856b0a66007c0208695001e348a1fcc2ff042e061204fc09f1a0a163467642ad846e18941fc82ac8b0f095c2b8cee3075e3b6a2b7c93b0fae24ba2b6cebd0baa3b1a28cc6d50a3115ae45a8ce0829706e40a5429599de0a546644569832e14d415f43ad81b607e215fc3ad057d159619383cf0ca2087c1278d57061a35ba294c1630a51158e6778d170b1a344a2aec1670aba385206fcd191a461634678406f864e0f3c328806f049e037c6d1455d875e386a2adc327079e194410f824f1ae9154e02b80590605153e127854f075e0eec6ce454f9b4e0ed46cd454d83ce060c1814549807635f22a2cc6f061a31c2299cd311a4a163467a452f87260eec6d1452d9a5233dc2c68d348a530c3465844c58cf634821c9cf671eb6163478240bd88d60e4c05e4423a162428c181413d937a03fc17e813d060502ae0f982eb1fb6108c26240878156021a211c5f90a8e108a292c39106dd0fc61f886ee8a331c6457a451186de13240f3806b08e1021e58a8b390a0a021a055c7950156021a281c573114226f42f344fb8b2625ba26fc2fd05fe01547cc44d7929e08f458644d395b22b4c57982d915c50c4e59a8b1b161e0b645a0419d9fc6107c2cc863d16162c640dc8313164e1bc427c819c898b11942fe449189220c0a25dc36f06d6102c1ad44b981ea185a05dc429017510ae054842b0a7d10de1a58436896f024404680c505c60ab2257c3c300a60ac221dc43b07f5038611580e089430cf43b6814a817b02f417f449f92da16644bc449d866e0bf224bc41913e5125608582fe817b17ec05e43ff89c20ffa201c4291f2d0ade01c82b6824313940904331866206a21e8c40307a10576134815c812b04e417f85f50129124602b80c2891f1e8c343815284c317b413044778c2217e423b8336814b029440244898bf2) (ReplayFast.packedGroup 6 0xbc1bb8243008900fe01f813907d500fe27884f3046d009e01f8027000600e47e9838109960dbc1b58245011e203c29d403f804e000c01c8381028607dc1248624804f000c01c84f109da132c0134039825e033a013c61d0012079c001825f09da13cc27384f10c4604a409b836b06de064c16d85db07ea08cc22b8027041a044c28b8075036e01c43498078800b21b4430841d10cd000e00182cd0846001200fc09b1122106c43740098f6a0bfa002c003000a13a4004804105f9002600480df0006001400f806f00b213a43d2842b0071007e06f80050012000c00f803f06d20734141403f87ea100c01f867107b100fe4de8045050500e633880ba803f2e241b74005800a0bf42fa8003050200242d1401184c6095c1f2803e800b037c7e9800900060b34002861d0c3217a42f7848f08f60fd414082ff032e04ec1cd80b104e63e941ec80e300ea06dc01c8406800b000c05480df1fa600241fa819701be0024071800300de184c10084a5000a145c0db827b00220fd413d828107b23f4c166823300a2123c23d801f0073347c12b8ee6803f0f2414c40058c260a740028011803208342328010800b184c10083f500de0a7414083d91fa60b341ae82f50466005409d8051091e11ec7ed87e701ea104c002836f0bae1724086801f038e08d2002c0f50aba161c002401f8a2e02244458d1f18ea007c01c80b51a36036421284fd0499038e2ed836e81bf00242ce40db818a0b82055c0f504a2161c67e406f80b211ac0084009800601bc004406d80da00fa004c2fd05da083c402800905560cc41b3400985fa17d416682d500121892037c19300de160c30e8003015326c430b86250bde0ef2037c00300de02a4116822b0126109c1bb81bb098609f2054c06f000608ac1168093084e0ddc1b782d717120b540548671132102a627787808137106420f887680df0dbc001860d0c3201bc235846707d501be5c4800305ae0b543068619098610e4338822b01fe011431280ab08d20bfc0878003059a123c28b86730dbe1974037809b04ae103c2c9883881370fec00f8cad197e321c0d7882480df112c6738edf01363622002c327079e1944037824f000901f629a861c80c734cc12b8efa802701f4112400580760c346ad4003800a108c009879f033a004c002800306ba0bd4247836f06d60bf410783030922175c2ed900b027a17d412980c30c4a006c019804f03ce0d042e484a5099614c42c082c50a4213ac27083d9015201c40c68a4b11ca2b2c0318acc815303d426c8cb7003e02a2009c0052146004a038c1ab10d1004e00982ff0bde185c00982ff00063f6c1b5825306de2e24002848f0ce6064c2ed80db00e211d429e407185fe17d41b786251eea14842ed85d70bf60dac19889bd1fb619cc0c985c906ba0bd4298858106b60b140088325028a071c00d82170d1e007c0f6807104ae20c206dc4cb03ee126441485971045004e001800505f6064c21f400583fe004c3cf8013000a0a4a067c3f906d5001600980050c39023e21485350c3e264402240058a2205fc001836b06820dbc16d81931f7a045400986171fa217a423d80050ade134c2ee86250bb208a41f78432800b000c1b782db06d600140ee808f019d0016001836f00263f4423d86170bd22e241b581931f7a0bec02a81591f7e0884162800502960afa002c36b0b8e11d41ae82f50c4a1fd427283ef07e6036c07180df000a103c079857d0af62cea079cf650a0632ba071c257081e038c1868e1481c70ed41c940db9c76036c06f8ce70a06338206dc0db064e0f3c328824f1b05036e1378ee8802707fc00940d3837e0b12038c0711cc6397c7358d6f1cca396c1b980d307a101c606d83ad0d1a42440be807100763602054c0390552017c044830d193a327c651840901c5021e06a878680730aec1618cf880270564001835d05ea14442c0801305fa083c18181e70bf617d42f782ef05da16b408a8133094a0dac0bf86c70062064c1b783410662094c16d85d70bb602a4162803909a60d740438387046e048407984d708c61bbc37b816912aa25944b9895d087a13e47f340f3881e337c1318e96810f03d426b808718ea066c665838f04960a544804039858a0d0408a80390ade11d4079823706ee04840db83d502d215aa079c0f302d3095c125830d191d03ce01f8cde8073164c01c401386de000c16b80f305e2000c16b851102d2160408a80550466052c017819704ce0b5c02a8233005e009c07985db00ea184c1568b7d0c4a004c26a8fa2855b0b5c5c483fb0b45027e1288257013d09a62b582690ad905ce66f83b91dc505a60018169032605ca144c28904a2095c680428999ca09a4764421184220c341848e0e84230c8c76a416986de06740b480f305e105a60018581033a26f402a817f0466052c364836f005e175c2ed8b8906ba065c17a816906c607b42c982c683db03d40f684d9006a00ec16841ed861a0e7a0cec1930007000c10884dd0005041e1ee83de81eb15c466f40038006003e7c9861c8007003c17e85ef0c2e160c007800307a5003e001800f01ea185c2f7843e81eb000c0078613087e160c1768233003617e42fa85fb0b860a22007c00f0e4a08b400184cb020e185c7e885e90bde03d417f8237027e00b42b44107845a184c2c189bd06d6041c1ce825506f6)))) (q (q (q (ReplayFast.packedGroup 6 0x844187813500fe39340e480990c96194432984bf079a19040fc82d30a02105c3164099843e0adc01d8ead1e62095479c4013842e076c0bd81d305ea07fc76a8e7f002608440bd81d31b2e01fc26d8099044e0a34872829e80272e243a78ead051a004c15b421783fe084c11081ff03a6084c10b81db044a04bc094800700b608a61138152844b0a24123830919ca098c0ba8e9d000e2e240c48d8700fe06c471f421383a607fc10942219cce095c65e42179daa095c686421382da08420edcfdb03a61b640ed81d303fe08420edc1db044e0a7a0e9c1d306aa3f6c3db821301fa078411386988427074c1aa8213041e1edc820818884271edc1aa81d3041e08347ed805503fe18cc33c805b0512044e0898838841b0b7405441d38f6e074c100c2271f1a020400b804903ef230c0c341d383a606240fb41ff9f2209120fbc05b03db1d8c0ce41e5929607b40f28003151507b618c89f883cb0c744a541d1891612141db41cd862e24120e2c8a7120a045c41941c389521b3a05cc3ed1ef602e421886b1046e202431f8270835706ac68440a985d602a20e0c035007a32220dfc4ff0b6a084a0ddc1bb06320c8442141bb920e0c6c41a41b7866609fa0d5c3b91e6d03fe2668516808b006c01781ab01fe06dc02287f8836f0efc16041ab8c420f0c7c680ef1fda00320d2c4c90f5e18743068582833f1edc171419d905a0c74420419b84b209bc66d4199862e241a0cbc28700d617820c7c0811f72032400b814e80830cec020418d9d060ed465b41618a821552018c20b054205840ad8031045d05f606482e282f71f043ea41718f7a02a20b7c3bb1a1104f609e892282d3052448f416389fe058a0a2c4ff083e05120b1c6030c52155c2a8415f858a3d820a5c4ff028b14ac17c871e827f0944794413d923a0e3c48d413b930604b44c3413989fa255a09bc137034a0cfc661413784ba092c1318cd882670e3c0964131883e0382096c4b30c0213fc441412b8832067a089c5931075043e1c7838d1501028e09680a2821b00bc393410385e60ce207cc54105c903d62c980a680b3016440240f38b42260a071c59f13dd008e224802281c3180c09840df8fba1b5a02cc04f00b1036629c836703ca147a02cc28b00b1033e270834e806304940998030819b038401840cb848611ec44640c381e210ca05ec31d10a90006429883f000101c603883490f1902ee2cf85a1133d02d62cf85a1132502c627383a2815f1fbc38e81e1067102b67de80a9859e1db41ac40a5814a32040ba8dc2814b05c40b78cb2813f027c0b781631b55027e6e1815f1bbd025679580951e71026e3e18706812f054c0b5409587663422049cddf061a3972047c5ef052d02362f685eb0709022630685c680e329941a18ab480db1a141a583491479017603683b100ba3d52036cf630e663d4202ec3ab1ebd016615782aa80530d243d940278b3602ba010c02102ea058c64b40219bbe059c65940118fde19e419c400580920c0a001c1ff0006001400885f50d3a0bf42b38027004226f401481930b0500a62f883a122521caa013c0110bea0bf42b385e90be6009c1fa8fd3000601c41b740278022188425d40118022064c2d880050006004434e8021005a006c2278583072e0e84175860f06de0dac2d582d5065e0e62010c445045608b40104011800a3ddc2d1400580061624002400d8c46187c00687ed080100160018fe3000a17d417f82fd00aa000c1b789bd008a0e94136813e800b0014008819300060e947f1802906de000c3078617074a3f8c21f85fb1fa616c40dc82db0bb6009c0388fb7087500a62a9814b0921004600180110c1e160c30b40118006183c1d28fe3000a01740dc802905fe0bf40bd818f045a016401f85471f4e00441b74029800a000c02e82eb05da00a411680a48053000c30785fb0c9e0e940368029073a0162036c5c308ed01761d28fe3087e0bac25d4059811a024c062812a8067027c134402785ae111c11a401f819a127a008cb8900ba0fea002c0890006183c30b8095000a160c00182270c1e185c02c83a105d60dac25d835b045a032c19b40058006089c246860f0c2e0e947f183030186006c19d856106de000c7f1820f074a0c0c061801509760e54027803309220d7417a836b03ba007c1d484310022023c1908004803f10c4013806d011e0c8400f40278862039c0138d150dce159204ac089012a0dbc00183a51fc6025c1758fdb00aa04fc0818390812f26f4001860f0c2e0e947f185830c4a13d42268097094614542d540978912137a04ac0030c1e185c044858305fa17e47f183a50332170c38a408f999e092c67140898006183c7e983a51fc60dbc16b843f0b6217ec177807100360fd4337407185ae08d419d844680df03e431740598ab2124a028c05902950106400867b0cfa131201fc45103a200c201cc4051a35009e0138419083e2512013c967083624fa001c003004e13741814003804e000c09790b0804f000c013803f008200e403784cb00a20dbc03882a701d20b8203cc6170bd208e2038c003008213cc0e0836a80df070c05e83808083000c020806f06de13b418181c5012d01be001813700820dac1b784ed00a202b40e04051881a0bf2020c003007200fc04a84ca807f18747c98027804e000c2a98fd3007e08dc1ce836f1eee) (ReplayFast.packedGroup 6 0x2aa42cc8aa2817b0c8405e831d0f5e18c45448aa1022e3f4c30c811b09822a8c0998a9482630c74551831d14ea183408d85790a820c8405e860f0bde086c18e8319152a274411f871b0e2e152c17f838f026a2a22095c0631df601ac09f411b863a2a92016c3c30059046606282e2822f257c08b83191439045e4af8003063a2aaa079c37d070615ca025c31d0095034e0e880d281c7014c04c40d98326168a067c2eb02e1026e0b180a680a70c6c190890b063603d2025c9db0b322752016c2b100960412000c00100060364113802d1412064c079402d8002000c06c802d1216064c449402d800603640e98001000603640168f91044e026c0ed8193048a033c0298064819f07fc029c23d095a0b1477240018006089c00080d9049e038a000c11700c2038c01685af01b2000404c814503ae033c02984f70e3e1d0c283850b03860854482411781b228ac2cc80e28003038c2cc815901b200047c88227141207fc0a484b1058a38743d18dd881c7000c06c80df81ea28a206cc31b045102e618481aa816f3b9466f83b31db5021e2568130805b00b47c880870b420c644b540879f22021c47f8193003d021e18c802c80a7021c27486190bda09f40a18227016e062405c80530c76068c06c409b844e033c04d821709c20dac3ee8200812f0c644bb40878c3217b41018227053e078c067402d9f22000c51280031f22038c0018f91005a27f40fe8618808f16844c3402d9f22089c0168003141500b600180011f2228c401682271f2218642f680011462011c04b87a1019e026c043822701bd033e7c8861d0a7a0d141b740979192116404c8141029214242558db109ee13fc282838903b6033c50b40478002050c016c32b03b5000600086190bde045417f8f91005a011c51785991449011e00086190bde045417f8f91005a28942d08193130d00b61248097000218642f7811505fe17a47c881791eee025c0008f91005a2bdc08d8872805b025c00086190bde045417f8f9102f2050c016831b10fa2264447812b10d500b600086190bde045417f85ed1f22089c505802d16121eb447781170486221a016c6190bde045417f822704bd000630c85ef022a0bfc1138001005a011c4a3831913e9011e01686190bde045417f8227048606ea018ca010b3227ea016c0010c3217bc08a82ff0c3a089c12d81ad012e093408c81c5120a0bdc13381870316085c1c484eb06d60dbc0fb804704c6005c01682bd00620cf2133c1e50aea058c4a741198c3217bc08a82ff0002025c12d822706320c8404c811903ca1b840c583c3030e0e2424c4119835a04547c882270231025e08a82670c3217b423986bf044e090c4048657012e044a131d0d1030d096e12d80010c3217bc08a82ff04c6099c44f831b0486044a133c1150c3217bc17f83190642090c04c4263918a0c64453425b800218642f7811505fe17b43d6824904b6074c482425b86360c64419424d92a20c645014001849a000430c85ef022a0bfc1138a1104b6076c4878261887a27b4515823f07e2117212dc0010c3217bc08a82ff044e11647c88143119a096c0c581870712098448742398b3228aa000c6190bde045417f823904ce00040e9822704c504660c5818707120982000c1430c3217bc08a82ff044e227c08c81130316061c10f838909d60dbc02380530932116c00042678472045408d8319044e044c131c18b043e037e270836b06de037c1004261847a087c2758047048a112a11cc6190bde045417f82270472097e126825484bb04a4053425581ea2822129ca0f049f166450442398472093608d822984520926113836b08e20dbc0768200847310f430c85ef022a0bfc0ed84a709fe08e404c8fc70a0e1c443cc4239822a08e2121c6190bda1afc2398809044e07da11cc36b06820f1c0c341f783ee0daa11ac925116207bc4b242338b322162117c321063a2172033c06719f6095c761406784a2019a0a2c4ad028908a618c811283f7071408c811b113d063e0018098831b063474440918302063a018c091006104ae1c5812a810f07ec1b74085810a021a112c5f304c108860b38528843f162410bc4c90a7e14e404d8f83068e005c0f1815684270e9c0ff419b8336343c12b8ed883ff08240ff89e68413000c49a831d14f107fe18c893483fb17a414041f988ce08da0edc0f5143d075e2cc8a1e83a70c8404c41bf8ece1e44484419da082083a0b7c16f138a2454001831d148105be18c891482d316a40df4099908e166404c41298c52155c0fe402380460f8a03cc02700f20c6c18c883680f301e401388450642242203cc02700f220dc18e800310ad01e6013831f0642000c490402780f2075c01384b910c221c411b8599025221da013c3e100f2075c11b80270252167c4344129897a185c30682c50252178c35782be8253185c2f4807c804f009c03cc4bd00f2075c0b480030c2e17fc30e84a506420c6c44f81bb025224120b4c0790c3a075c30b84a50bfe0c7c19088a3123e24740b4850d087a0822094c43d0a1a052410440dd9e7a05bc79b40d781aa035c73a4099909a06740c9883d108d004e0ed821702f6074c1098d0d03fe39fc0ba8013025e04a411482108027074c0ed821702f6004c1098d0c8027074c0ff81db042e05ec76a805f00263c5415a80dd06be39fc4948771105e)) (q (ReplayFast.packedGroup 6 0x276c4eb89dd138608f421b82e906960ae200ec029003a09641288309006a00f401c819b00d63c6201cc029003a096401a803d061a094401c84111c1205b402184950245010e01c801d04b209441868e0903c2053c39b88c2807300a400e8259006a0c3412b82df0816036c17083c101a203a40788ca518f600e433b817f000100e600e825704b23304190831d063232240e081b5007232bc0e4806e8073007412c82571a5e33041868ca50476017c190831d071204243f780430316018c072848d039e00e4042403d90c61b0407d4035803a0c34125825900520c8418c803510c603ec6fa816d0da60c0c04c8181000100d6146801d061a0c24128825906420c6401a82a1054a104478c8e091b2605b406b8dd50366391c1b78352806b00741868309047a0c8418e8319006a00f404c89d70e6e0dc47cf89dd139e076c26380478bca273201ec035003a0c341288259007a019413b841102da382201ec01d0612094412c81b703363c640b6815b05fe06042f7861a806b000c00e830d04ae094412c80351c1201ac652403586d6078419083190132185c39b835b0bde0e2419e401d803a0dac01e401d807a007403484110cce09bc0148321063a0c64734861700f201b477b80f105c20a3404782a71b1600d4023408f803a09bc0348411007a185c18c807900da3bdc07885ef0b561ffc1b6406d8c1e01b4734407980f20dc400181da80db148429380251df5011e0e381dd023e06c4720403d803a01a4208802902fa0d6400e80690cce104401482df02fa04641378321063206dc0cd809b01320074034819b04de06dc208802902fa0b7c08c866706420c7418c873706e2026c4e7851d03b6277427f8efa803b0c8418e8319003a33a401e804701321cdc1b889dd139e076c27f8efb0a2e00940db816d03023be40fa84a71399011e01e801d19d2011c03687ef0e6e0e22036c03d003a33a41908e4100da05b47348fdb1b9e0d540d78ed9000e091c0c0808f0c3501b601e801d19d2011e0db83550f6e067201ec003003a33a4190831d063202641e18d8b000202440c18e011cd2373c0e580f701aa06d401e862e803b0074014831d0632011c054804704ca01b4107886306aa03b414280fd060501b60238029063a428c39b837100c241042bf83e9153a2b2455984ff022d0076333841100da066c1858c91008e00740148321063a0c6416f817d013602a64ed857f1391026e150822b045a02a40038737103e0dfa036c4110052067c023c02906323f4403080030af615fc5174029808e000c1908029063a21642c9885a8053011c04d85ef016e18740988fd30136183c05b82c5008e0b34094802901961042014c047063a091407d813300ca04b40cd802902a101961aa87b7041900a61228047025a066c036845500ca00a205bc09b008e17bc30782ff052e0b347e980cb05fa02dc82086d10f6e0b1419440b7808e026c2f78fd30196184c30782ff002604ac2f482cd08c20b143128095046e0fcc05c4095816e0c2404a40b9817205ca095c09b0c26011c2f7860f059a0c74538813514ee1bb4095413582520c7404d85e90b3e3dd45374129808e082418e8fd3156e026c3078a97008e0b3454685ef095204a4264812a825315ec18e8abd152e04a4556409b9fa60c7430b87af0c3215d4260809b152e2af45568ab70253058c55c409b8c3213042528047059a1ebc7e9831d01362abc5618a99151e29ec27f82190c0a10f437d87470dde1ce47ef409b8c32130418e809b018f164c54d409b8c12186425287af008e0b3418e809b152629c40f2823f09fe1c8420a842d0e8a1ea4241409b847a1ebc30b8575063a019453b8a7f09fe04a453e4065847e0fc437d404786420c6404c831d008e27544e489dd1fa63f8c30289d7139e08f42a0823f0e361c8c37886470b3e272c37d89cd098e13bc31d82c506aa270c174834b03aa0c5423c8f38808f011c2ba8321063202640188fd300023f8c04384c903b6064c04d8065026a1684063813b130104d65188a1104c2280a032c319008e15d419080991fa63f8c04380010992076c04d819300ca0e3c3d5409b9456289404d8a08808f3f4c12283210632026418e81350062064c118886301f60b6c7c68049078609e409f8047144904fe11e813f0af215ec0ff413f84623a846c58dcf043a39a209ac9d513ae27242be8737047a0b14774413394fe0814561413183060bfa096c20f0b0a0642095c01305fd046e270821e810f131c000403180021324263811b1fc615d425280bd063200c412a8fd30632076c27c808713da27a411e825c810f182c27c84410632021c0958a25047a3f9c37e84150aaa150c053412b8c16081a043c9fb13fa08fc3d88fe680630c6426380311fc60c6426481db00c2094c30580bd09f211042528087145211743778f710dee11fc1858768810f182c27c8441083e166429587110a0e11fc18580871455046e7f184c91fa21c2c08d8245022d046e18c828e822f045c12c824b02563aea08bcefb04ca09bc1358e9f19ce01ac76540bd8632045c50a80030179045e1908319017a045c0c7403f8c420bac10784a1041600fa08bc319017a000c4f280011fc6045c26384c9140a27dc0ed8599071e286c0968796817b0c7408d831d14ea04c418c89d10eb602f2098c31d14ea0c7409880bd0237) (ReplayFast.packedGroup 6 0x1c7ee811308460bac00180af0ede002c02d80270995008e005869d05d6008c30682c4804718840d0401582fe02ba008c581044e0b12005c011002a002c30c401180163f6c17580111fc6006e7ed816d05d600441c48050802b0054175800b05fa3e4c04481970311005e2e385e0802b002c003842300b6044a005c62105d60bf47ed86130522001c0018015015e108c089831f066a002c00b84c30279005e003811302ea000c067842304420bac05782fd03e21dbc00d40158006033c31082eb05fa3f6c309829102fe1ebc263801501a6146a00ac61309823f6c0c1817f0006188417580cf002a008c18682fd000e00a403281a11d8a005c730402981a60ca2011c2eb05fa000c0678621003600ec01181a10651008e17582fd0006033c31080650342378c7028e1b1bf20ad40ae85c9018d006e0038003191a32441848c9700ca325400bc365027900563098067002e005464d40178c260c3400a8cde80170bac00180cf0c42002c1108c8c802b00dc014400b82ce034c6f14009801213bc16680170c3217b40058015073611b408684af0315005e16680b709d20e94000801701fe00b40118001074a020405b84e909de13e4060801b0546057a00dc0010862006c7b4402d859a0c5c003890a80471d840ed401b811e02ac5424017816e13c427484ef074a00042d080bb103a02d42cf899d117613f406082408013002430c85ed08e60e943d190b10035002623680090085005638684730cb2002c00a80eb074a000430e8f8302ee0ac408282cd00450056237827d08e6196400b83a5002a0b3421180238f46006e02d803e802b186430685ef074a02dc07f8001002a410485880c90f6e049c40a833901a900660378522802f079c00583a50c32183400a8f8f00590056162807480170f5c2748019002a005c011801b074a002c23980491f520102005c3d7009a11b400a8017003618641d280010bde002c0c5815302d607b2020c01b00ae01540278075056210c42ed82a30081016602c90d2813b188400390b302f6027206ec07907f9036e059863a8187177406185de81ab01bc06a40d792160c5c49140d58a4606fa068c7fb017901b603680cd89920002045c003000e022a065ce87196e01847444087810e01b2063c7b7087100c61da8030818312b401840bd899a147a035c34f00d502e6164806a816f138c03540b389c201aa058c61f00d5008e27780228157107c01840a991f6165c4aa40a1831a00c202ec05d0061026e2638042813315dc018400d8c420032020c0410061025625480308017002c066408f883200c2045c1fb0ef501d603a8030810b3c3c1b28e768103031c54b407f800e044c18f892080f31394035406f800e05ea036c003008501ae03580070b262572035c00712b501a61d9803080cf0ebc0184063800e007a030c3bb0061017e1c7803080b30c2c3c5405188c21b62025c371004d011e18f80328087001c0298112807f001c089403981ba066c1094033800e2472018c007042500363e6800c805307447d440078052001c017c9bd113900a618c802901be0c6411c803906420c6404c8031023600a4030803906420c640ed841f000200d42528253003b05a4053400786420c6400e803506420c640178099003a001c08d8030800f001c1908319005e026400e81b90061001e18c802f03b600a400e800706820004252803f04a603840198a36807f00a418c80610eea125a017c003003b00a4190831d003a08cc117401d8052170c0178039000e022c1aa820f1fb6015409282231fba0bac310860d0e5a17f40d0844d007d001e014801d0086001c2638f92800f00a41b5831d000e2aec2c98ac4800f0dac01480610086069400e8583063a001c54981e5083e3e4425284c1150e05a4548400786d600a402181a5063a001c2cc8aac800f0dac01480610086001c18e8599083e12cc55e821109822a5c0b48ab880870dac014822f06420c74119403d81920a5c7ee80b10ff900d67f1818e80670c6411c402f803a00a42c14007807a000c01e803500520c8418e802f045e1fbc0a781530db205f42c4800710ae0324014806101020acc20f834d1e2500be00e8029007a011c2c1860d00c212dc0288045005e083c02c8fda805f00f40238029096e0144022801d0b061834030804b059a00d418e802f00b20bfc02182370b8603cc23b8157019205f40d4904100ce00cc0878ab88087011c01e802900c200742c1860d00a2011402c8379008e00f40148061003a160c306804500b20bfc0d2804b006a01fc090805f03020a1c7c683c31f12010a02fc31d017a017c3068029031613040ab817d0b8606a4079803280bf2ac45228ac7032a238202cc03d059a05b40bf812f0b1e0bec01b8094805f00a425b8051005e012c00e836106060bf4402805902da028409b817d016611dc0ab405180961274115837e809708b42214047808e05fc00e80291f25011e01e802905be0c0c1fa82cd006a011c0c584c10992055c030805105663ea40554047807a09d41814043863a010c24d852311bd010e184844b048d00f61b5803980520c640254035828e0c8418e83190216040401c83010132053401e803506d627744e189cf0f5e18c41a5804703b500d618c801d00520c7401a403d8212040a01cc1010216005c01580c0806b17fc309860d0002))) (q (q (ReplayFast.packedGroup 5 0x20c0ab400d80621a840018005013a008c1668015000e006c00c81e3046e18940068078806300bc01182cd002a0e240018007003600647e9802d03c60acc0be8037007607a411b8031001b003479d403b8006001c00d80191cee02147978f330a4e248201bc015005a078c0118fd3005e0b341c48003003205f4003813d01ce1ee4006803180f201ac2e18224805b00b400a4023802a001c00d81130f46008a016c157053e1a1a00ac02f000e005408982cd0006006c00c803d1bee00b401d8005030a045409780310d5a0c1401b403b800e005401d8112807b00b4003801502260c441838037007712940028188806f0064003801502260b34001801b001600140c28115025e00c44a9896902de079421e845f0dde3dc436583c508420cb42c58234806300c401b82d907ce020201bc03303de229a018c92903de22ca016c01b0125005600d8014805707742d540278006009a00cc01b003100a67958d0900d23ce200cc589000600643d7860d00160d5400385e9059a3dd411b80e7058a3caa00cc019004f002c1aa4023813e055405240198b1200fc00c82ff0222027a00cc03f0b121e8c00ac00500410036006813912a5003627c850512d1001600680ef0009003621183c3001a0d840979041007a06f2006c00d000b41040028f8c801b3f8c00640138006002c1aa80710936001c456400d819200341f480bd0166087a006c00d059a000c29e8015003207940038013012a254a00cc00300160d5400c4015801a01dc06480c5030e055c0158434801b0f0c001800d116e0b3430981830992005417f80910006002c1aa85fb0c9e0d5c00dc00b000601ba00ac3e90122184c1e18003001a032405f829b034207a42fd807301720fec001800b06aa16dc0b284cf000e05ec0738e488017000c175800b0046009c00d82fd1fb600541e190b120820b340928183019203bc02e871d102a1a5c31f80dc802b00540168030802b3f6c00582eb0006187400a8028805b006c011800b0c4200b430b8709011a3dd417582fd1fb6009c00381f3000607c40ec80ac805b00b400d40318036008c00580a1019600b61f9863a8037002c00d87370016006c25e802d004e001c0118036803700b40058fdb006200ec00d80290306187200dcfdb02fe006a014c0230016000c06780291dd20c3471040298082008c00180cf005101060118003019e0184771830d1c3500ee01380070046002c01bc003084607c406540318016012a016c00b0c4201f400584311fa6030a013c0071fba044c21182eb000602bc011800b019e041c0138335006200a63628cde804f0bac17e80270c1e1dbc31083f6804f) (ReplayFast.packedGroup 4 0x3e44b040158016000425280148033001c7e9801e802f01b4002800b010e079408e88ac802b3f0437f805f115d004e47c85a112990016031800301b213cc7bb804306d6028c002400b800e002c00189030b3e242a006c0030085002e005801501460dac2798f77000b01144d680048017004c00180171fa628a4009800d000212940018a091456002c0ed80ab0039005e00c8013001a000425280031412289451580170016076a00cc0190026000c0c98a288017033400540198026000c4c280030b2e029a00bc0ab0295005600180e2801713ac0054013800603d2005c003010e0504312807b0015003600180530069002e043808b034d001631d862508ea00ac0588b7d0a25000e003800d00063f8c08940038006002c1aa800d074a001c00d801902b2011c03f84b5002607ac73f80050042123473c4013800600341d2800b06aa006c0098005013a001c7bb862503f2039c68381751ced004e113800d804e00c401182cd002a0e240a38003000e006c00c8005013a003401682c5005205fc00b87f51eee16fc009401780620b14006801b1e5600c4017800500360b1401c8023002a0034014817f0606000c04e82cd0712051c003801701ce2ebc7bb8012802f005c2c140138036006424d8013115222cc2f288a6801b008c1668015001a)) (q (ReplayFast.packedGroup 3 0x442f780170086002410b40159ec2006400a801b1e71006606880da802f004c003801d018213fc7b080190a3a3ce40ef83390035002e00580168003001c0004019804a057a009c0130031000600080d6803b00040df401b800205ea00cc0010101005e0008032802b00041aa4013800e0662005c00703990016000800309a100060018043000e007c0038fe30002064c0544001800e021c000801f0326004a000c017000e001400a86ef0dee1bd420a843d002e182c003801900160004252801b012e120418689710132058200dc6f71ee213fc02c4017800e021c0668019001600042528963002e079421e845f0dde) (ReplayFast.packedGroup 2 0x1c001809b0012001c25280030086007400580010982017c0098fc1087a1bbc37b80050c1611f2004c00709920032003c227000a000c7c880070026003c30e80110c3200042f780170012002c04a805f002a3d4427b8537046d00260078619000600141138f910c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29816 : (runProg 6 (evenMask 217) (s29816,get4 s29816 0) p29816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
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
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h35 h46 h54 h64 h80 h84 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s29816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4634 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u118 118),Z6416,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),Z7225,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4867 u127 127),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1048,Z5598,Z1048,Z1048⟩,⟨(R Z2213 u35 35),Z6739,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3445,(R Z7458 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5069 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5742 u114 114) u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2409,Z6835,Z2409,Z2409⟩,⟨Z3733,Z7654,Z3733,Z3733⟩⟩,⟨⟨Z581,Z5198,Z581,Z581⟩,⟨(R u65 Z1701 65),Z6096,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u124 Z2697 124),Z6963,(R u124 Z2697 124),(R u124 Z2697 124)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4733 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,(R Z5399 u117 117),Z879,Z879⟩,⟨Z2052,Z6488,Z2052,Z2052⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7276 u35 35),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z289,(R Z4907 u84 84),Z289,Z289⟩,⟨Z1103,Z5625,Z1103,Z1103⟩,⟨Z2240,Z6760,Z2240,Z2240⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩,⟨⟨Z462,(R Z5120 u84 84),Z462,Z462⟩,⟨(R u28 (R u27 Z1402 27) 28),(R Z5819 u117 117),(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨Z2454,(R Z6867 u35 35),Z2454,Z2454⟩,⟨Z3791,Z7719,Z3791,Z3791⟩⟩,⟨⟨Z625,(R Z5262 u114 114),Z625,Z625⟩,⟨Z1805,Z6184,Z1805,Z1805⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7016 u35 35),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4786,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5514,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2095 57),Z6600,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7330,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z316 7),(R Z4931 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z5644,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u124 Z2278 124),(R Z6791 u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3579,Z7576,Z3579,Z3579⟩⟩,⟨⟨Z489,(R (R Z5142 u84 84) u114 114),Z489,Z489⟩,⟨Z1553,(R (R Z5870 u117 117) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z6889,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3882,Z7783,Z3882,Z3882⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5309 u117 117) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1873,Z6260,Z1873,Z1873⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7069 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4838 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z5563,Z983,Z983⟩,⟨(R Z2160 u58 58),Z6684,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3384,(R (R Z7416 u35 35) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z342 7),(R Z4987 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5686 u100 100) u127 127),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u126 Z2377 126),Z6812,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3663,(R Z7612 u35 35),Z3663,Z3663⟩⟩,⟨⟨Z551,(R (R Z5172 u84 84) u114 114),Z551,Z551⟩,⟨(R u28 Z1612 28),Z6020,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2649,Z6918,Z2649,Z2649⟩,⟨Z4030,(R Z7827 u35 35),Z4030,Z4030⟩⟩,⟨⟨(R u71 Z748 71),(R Z5353 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R Z6332 u80 80),Z1924,Z1924⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7194 u80 80),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4650 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5384 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),Z6436,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7246,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4875 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1074 u117 117),Z5609,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2222,Z6746,Z2222,Z2222⟩,⟨Z3469,(R (R Z7472 u35 35) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z424 65),(R Z5081 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5756,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2423,(R Z6849 u35 35),Z2423,Z2423⟩,⟨Z3756,Z7673,Z3756,Z3756⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5204 u117 117),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1720,(R Z6112 u80 80),Z1720,Z1720⟩,⟨(R u54 Z2729 54),Z6968,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4747 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,(R Z5405 u114 114),Z888,Z888⟩,⟨Z2070,Z6512,Z2070,Z2070⟩,⟨(R (R Z3232 u61 61) u64 64),Z7284,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z294,(R Z4912 u84 84),Z294,Z294⟩,⟨(R Z1123 u94 94),Z5629,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2244,(R Z6764 u80 80),Z2244,Z2244⟩,⟨Z3517,Z7520,Z3517,Z3517⟩⟩,⟨⟨Z472,(R (R Z5126 u84 84) u127 127),Z472,Z472⟩,⟨Z1447,Z5829,Z1447,Z1447⟩,⟨Z2472,Z6872,Z2472,Z2472⟩,⟨Z3825,Z7730,Z3825,Z3825⟩⟩,⟨⟨Z650,Z5277,Z650,Z650⟩,⟨(R Z1817 u103 103),(R Z6208 u35 35),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2827,(R Z7038 u80 80),Z2827,Z2827⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5520 u127 127),Z971,Z971⟩,⟨(R u121 Z2117 121),(R Z6632 u35 35),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z7362,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z320 71),Z4947,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,(R Z5651 u127 127),Z1195,Z1195⟩,⟨(R u124 Z2287 124),Z6798,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3586,Z7584,Z3586,Z3586⟩⟩,⟨⟨(R u27 Z503 27),(R Z5149 u84 84),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u27 Z1560 27),Z5968,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2548 121),(R Z6894 u35 35),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3886,Z7787,Z3886,Z3886⟩⟩,⟨⟨(R u7 Z707 7),(R Z5340 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z6276,Z1879,Z1879⟩,⟨Z2878,(R Z7078 u80 80),Z2878,Z2878⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4843 u100 100) u114 114),Z141,Z141⟩,⟨(R u28 Z987 28),(R Z5580 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2175,Z6708,Z2175,Z2175⟩,⟨Z3390,(R Z7421 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z363 71),(R Z5008 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5695 u100 100) u114 114),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u126 Z2386 126),Z6816,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3691,(R Z7616 u35 35),Z3691,Z3691⟩⟩,⟨⟨Z555,(R (R Z5177 u84 84) u127 127),Z555,Z555⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6036,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2658,Z6926,Z2658,Z2658⟩,⟨(R Z4126 u84 84),Z7843,(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩,⟨⟨Z762,(R Z5358 u100 100),Z762,Z762⟩,⟨Z1931,(R Z6348 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z7198 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4674 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5389 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2031,Z6452,Z2031,Z2031⟩,⟨(R u121 Z3058 121),Z7262,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4886,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5613 u117 117),Z1079,Z1079⟩,⟨Z2230,Z6751,Z2230,Z2230⟩,⟨Z3473,Z7490,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z431 65),(R Z5102 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 (R u27 Z1351 27) 28),(R Z5792 u117 117),(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨Z2431,(R Z6856 u35 35),Z2431,Z2431⟩,⟨Z3760,Z7699,Z3760,Z3760⟩⟩,⟨⟨Z605,(R Z5234 u127 127),Z605,Z605⟩,⟨Z1729,Z6136,Z1729,Z1729⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6986,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4756 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5411 u127 127),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6532,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3317,(R Z7299 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z298,(R (R Z4917 u84 84) u117 117),Z298,Z298⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5634 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2251,(R Z6780 u80 80),Z2251,Z2251⟩,⟨Z3524,Z7540,Z3524,Z3524⟩⟩,⟨⟨Z479,(R (R Z5130 u84 84) u100 100),Z479,Z479⟩,⟨Z1484,(R Z5836 u127 127),Z1484,Z1484⟩,⟨Z2481,Z6877,Z2481,Z2481⟩,⟨Z3841,Z7772,Z3841,Z3841⟩⟩,⟨⟨Z654,(R Z5286 u114 114),Z654,Z654⟩,⟨Z1832,Z6224,Z1832,Z1832⟩,⟨Z2833,Z7049,Z2833,Z2833⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z975 28),Z5534,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2125 121),(R Z6648 u35 35),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7377 u35 35),Z3355,Z3355⟩⟩,⟨⟨Z334,Z4968,Z334,Z334⟩,⟨Z1206,(R Z5665 u100 100),Z1206,Z1206⟩,⟨(R (R Z2316 u46 46) u61 61),Z6803,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3596,(R Z7598 u35 35),Z3596,Z3596⟩⟩,⟨⟨Z541,(R (R Z5156 u84 84) u127 127),Z541,Z541⟩,⟨Z1582,Z5984,Z1582,Z1582⟩,⟨(R Z2634 u35 35),Z6898,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨(R Z4002 u100 100),(R Z7799 u35 35),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u7 Z716 7),Z5344,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R Z6296 u80 80),Z1894,Z1894⟩,⟨Z2888,Z7112,Z2888,Z2888⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4853 u114 114),Z163,Z163⟩,⟨Z1023,(R Z5588 u100 100),Z1023,Z1023⟩,⟨(R Z2185 u122 122),Z6718,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3418,(R Z7440 u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z370 71),(R Z5032 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R Z5702 u100 100) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2393 126),(R Z6822 u35 35),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,Z7621,Z3708,Z3708⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z5182 u84 84) u114 114) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1659,Z6052,Z1659,Z1659⟩,⟨Z2663,(R Z6937 u80 80),Z2663,Z2663⟩,(R Z4139 u84 84)⟩,⟨⟨Z777,(R Z5369 u117 117),Z777,Z777⟩,⟨Z1954,Z6368,Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z7206,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4690 u114 114) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5393 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,Z6472,Z2041,Z2041⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7267,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z268,(R Z4897 u127 127),Z268,Z268⟩,⟨(R u54 Z1086 54),Z5620,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,⟨Z3493,Z7495,Z3493,Z3493⟩⟩,⟨⟨Z453,(R (R Z5114 u84 84) u127 127),Z453,Z453⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5803 u114 114) u117 117),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R Z2449 u103 103),(R Z6863 u35 35),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3784,Z7703,Z3784,Z3784⟩⟩,⟨⟨Z618,(R Z5247 u100 100),Z618,Z618⟩,⟨(R Z1760 u100 100),Z6168,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7010,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4762 u84 84) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u27 Z919 27),(R Z5509 u100 100),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6584,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z306 7),(R Z4925 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R Z5639 u114 114) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,(R Z6787 u80 80),Z2260,Z2260⟩,⟨Z3550,Z7556,Z3550,Z3550⟩⟩,⟨⟨Z485,(R (R Z5135 u84 84) u100 100),Z485,Z485⟩,⟨(R Z1496 u94 94),(R Z5851 u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6885,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3868,(R Z7778 u35 35),Z3868,Z3868⟩⟩,⟨⟨Z683,(R (R Z5299 u114 114) u117 117),Z683,Z683⟩,⟨Z1836,Z6240,Z1836,Z1836⟩,⟨Z2840,Z7060,Z2840,Z2840⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4832 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z979 28),(R Z5558 u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2136,Z6664,Z2136,Z2136⟩,⟨Z3375,(R Z7405 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z338 7),Z4976,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,(R (R Z5676 u100 100) u117 117),Z1224,Z1224⟩,⟨Z2342,Z6807,Z2342,Z2342⟩,⟨Z3610,Z7603,Z3610,Z3610⟩⟩,⟨⟨Z546,(R Z5165 u84 84),Z546,Z546⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z6004 u35 35),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2642,Z6903,Z2642,Z2642⟩,⟨Z4021,(R Z7820 u35 35),Z4021,Z4021⟩⟩,⟨⟨(R u7 Z725 7),(R Z5348 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u103 103),(R Z6316 u80 80),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2914,(R Z7154 u35 35),Z2914,Z2914⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4859,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1038,(R (R Z5592 u100 100) u114 114),Z1038,Z1038⟩,⟨Z2193,Z6726,Z2193,Z2193⟩,⟨Z3427,(R (R Z7454 u35 35) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z5063 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5717,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2402,Z6828,Z2402,Z2402⟩,⟨Z3718,Z7628,Z3718,Z3718⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z5187 u84 84) u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1694 65),(R Z6076 u35 35),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2670,(R Z6942 u80 80),Z2670,Z2670⟩,(R Z4154 u84 84)⟩,⟨⟨Z783,Z5375,Z783,Z783⟩,⟨Z1968,Z6396,Z1968,Z1968⟩,⟨(R u121 Z2962 121),(R Z7220 u35 35),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R Z5381 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1981 7),(R Z6424 u35 35),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),Z7232,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z194,Z4868,Z194,Z194⟩,⟨Z1049,Z5601,Z1049,Z1049⟩,⟨(R Z2214 u35 35),Z6742,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3446,(R (R Z7461 u35 35) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),(R Z5077 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5747 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2412,Z6837,Z2412,Z2412⟩,⟨Z3735,Z7661,Z3735,Z3735⟩⟩,⟨⟨Z587,Z5199,Z587,Z587⟩,⟨(R u65 Z1704 65),Z6100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z6964 u35 35),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4734,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R Z5402 u127 127),Z882,Z882⟩,⟨Z2053,Z6492,Z2053,Z2053⟩,⟨(R u126 Z3198 126),Z7278,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z291,(R Z4908 u84 84),Z291,Z291⟩,⟨Z1105,(R Z5626 u114 114),Z1105,Z1105⟩,⟨Z2241,Z6761,Z2241,Z2241⟩,⟨Z3503,Z7500,Z3503,Z3503⟩⟩,⟨⟨Z464,(R (R Z5121 u84 84) u114 114),Z464,Z464⟩,⟨(R u28 Z1405 28),Z5820,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2459,(R Z6868 u35 35),Z2459,Z2459⟩,⟨Z3792,Z7720,Z3792,Z3792⟩⟩,⟨⟨Z646,(R Z5264 u117 117),Z646,Z646⟩,⟨(R (R Z1813 u100 100) u103 103),Z6188,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7017 u35 35),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4790,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z5516,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2100 57),(R Z6604 u35 35),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z317 7),(R Z4933 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5646 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u124 Z2280 124),Z6793,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3582,Z7580,Z3582,Z3582⟩⟩,⟨⟨Z491,(R (R Z5144 u84 84) u117 117),Z491,Z491⟩,⟨(R u27 Z1554 27),Z5956,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3883,Z7784,Z3883,Z3883⟩⟩,⟨⟨(R Z703 u94 94),Z5327,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1874,Z6264,Z1874,Z1874⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z7073 u80 80),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4839 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),(R Z5565 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6688,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,(R Z7417 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z343 7),(R Z4990 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5689 u100 100) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u126 Z2380 126),Z6813,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3666,(R Z7613 u35 35),Z3666,Z3666⟩⟩,⟨⟨(R u28 Z552 28),(R Z5173 u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1614,Z6024,Z1614,Z1614⟩,⟨Z2651,Z6919,Z2651,Z2651⟩,⟨Z4038,(R Z7828 u35 35),Z4038,Z4038⟩⟩,⟨⟨(R u71 Z749 71),(R Z5354 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1925,(R Z6336 u80 80),Z1925,Z1925⟩,⟨(R (R Z2930 u118 118) u128 128),(R (R Z7195 u35 35) u80 80),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z5385,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z6440,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7258 u35 35),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4876,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u87 87) u117 117),Z5610,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2223,Z6748,Z2223,Z2223⟩,⟨Z3470,(R Z7474 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5082 u84 84) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5775 u114 114) u117 117),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2425,Z6850,Z2425,Z2425⟩,⟨Z3757,Z7674,Z3757,Z3757⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5222,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1723,Z6116,Z1723,Z1723⟩,⟨Z2732,Z6969,Z2732,Z2732⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4750 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R Z5407 u114 114) u127 127),Z895,Z895⟩,⟨Z2071,Z6516,Z2071,Z2071⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7293 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z295,(R Z4913 u84 84),Z295,Z295⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5631 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2246,Z6773,Z2246,Z2246⟩,⟨Z3519,Z7533,Z3519,Z3519⟩⟩,⟨⟨Z476,(R (R Z5127 u84 84) u100 100),Z476,Z476⟩,⟨Z1461,(R Z5831 u127 127),Z1461,Z1461⟩,⟨(R (R Z2475 u46 46) u64 64),Z6873,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3830,(R Z7769 u35 35),Z3830,Z3830⟩⟩,⟨⟨Z651,Z5278,Z651,Z651⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,⟨Z2828,Z7044,Z2828,Z2828⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4795 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z972 28),(R Z5521 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2119 121),(R Z6636 u35 35),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7364,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z324 71),(R Z4948 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5653 u100 100),Z1197,Z1197⟩,⟨(R Z2290 u100 100),(R Z6799 u35 35),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3589,Z7585,Z3589,Z3589⟩⟩,⟨⟨Z515,(R Z5150 u84 84),Z515,Z515⟩,⟨(R u27 Z1566 27),(R Z5972 u80 80),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2584 u58 58),Z6895,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨(R Z3978 u84 84),Z7788,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u7 Z710 7),Z5341,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1885,Z6284,Z1885,Z1885⟩,⟨(R u54 Z2882 54),Z7089,(R u54 Z2882 54),(R u54 Z2882 54)⟩,(R Z4469 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4844 u100 100),Z160,Z160⟩,⟨(R u28 Z988 28),(R (R Z5583 u117 117) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2177,Z6712,Z2177,Z2177⟩,⟨Z3412,(R Z7422 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z364 71),Z5016,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R (R Z5698 u100 100) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2388 126),Z6817,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3694,Z7618,Z3694,Z3694⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z5178 u84 84) u114 114),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6040,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2659,Z6928,Z2659,Z2659⟩,(R Z4134 u84 84)⟩,⟨⟨Z770,(R (R Z5359 u100 100) u117 117),Z770,Z770⟩,⟨Z1937,Z6352,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z7199 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4680 u114 114) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5390,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2032,Z6460,Z2032,Z2032⟩,⟨(R u124 Z3105 124),Z7263,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4888 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5616 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2232,Z6752,Z2232,Z2232⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨Z436,(R Z5107 u84 84),Z436,Z436⟩,⟨(R u27 Z1358 27),Z5793,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2434,Z6857,Z2434,Z2434⟩,⟨Z3762,Z7700,Z3762,Z3762⟩⟩,⟨⟨Z606,Z5236,Z606,Z606⟩,⟨Z1743,(R Z6144 u35 35),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6990,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4214⟩⟩,⟨⟨⟨Z35,(R Z4758 u84 84),Z35,Z35⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5412 u117 117),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6572,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3318,(R Z7301 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4920 u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5635,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2253,(R Z6784 u80 80),Z2253,Z2253⟩,⟨Z3545,(R Z7546 u35 35),Z3545,Z3545⟩⟩,⟨⟨Z480,(R (R Z5131 u84 84) u100 100),Z480,Z480⟩,⟨Z1485,(R (R Z5839 u114 114) u117 117),Z1485,Z1485⟩,⟨Z2485,Z6881,Z2485,Z2485⟩,⟨Z3854,Z7773,Z3854,Z3854⟩⟩,⟨⟨Z657,(R Z5288 u117 117),Z657,Z657⟩,⟨Z1833,Z6228,Z1833,Z1833⟩,⟨Z2836,Z7054,Z2836,Z2836⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4825 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5538 u117 117),Z976,Z976⟩,⟨(R u121 Z2126 121),(R Z6652 u35 35),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,Z7383,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4971,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1207,(R (R Z5668 u100 100) u117 117),Z1207,Z1207⟩,⟨(R (R Z2318 u46 46) u61 61),Z6804,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3606,Z7599,Z3606,Z3606⟩⟩,⟨⟨(R Z543 u91 91),(R Z5158 u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1600 u87 87) u91 91),Z5988,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2635,Z6899,Z2635,Z2635⟩,⟨Z4006,(R Z7800 u35 35),Z4006,Z4006⟩⟩,⟨⟨(R u7 Z719 7),Z5345,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,(R Z6300 u80 80),Z1895,Z1895⟩,⟨Z2897,Z7122,Z2897,Z2897⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨Z164,Z4854,Z164,Z164⟩,⟨Z1025,(R Z5589 u100 100),Z1025,Z1025⟩,⟨(R Z2186 u122 122),Z6723,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3422,(R Z7441 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z386 u80 80),(R Z5035 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1280 121),(R (R (R Z5704 u100 100) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2394 126),Z6823,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z7622,Z3710,Z3710⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z5183 u84 84) u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u1 Z1666 1),Z6056,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z6938 u80 80),Z2665,Z2665⟩,(R Z4140 u84 84)⟩,⟨⟨Z779,Z5370,Z779,Z779⟩,⟨Z1961,(R Z6376 u35 35),Z1961,Z1961⟩,⟨(R u121 Z2959 121),Z7209,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4698,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z5394,Z864,Z864⟩,⟨Z2042,Z6476,Z2042,Z2042⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z7273 u35 35),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z269,(R (R Z4900 u117 117) u127 127),Z269,Z269⟩,⟨Z1088,(R Z5621 u117 117),Z1088,Z1088⟩,⟨Z2237,(R Z6757 u35 35),Z2237,Z2237⟩,⟨Z3495,Z7496,Z3495,Z3495⟩⟩,⟨⟨Z456,(R (R Z5115 u84 84) u100 100),Z456,Z456⟩,⟨(R u28 (R u27 Z1397 27) 28),(R Z5811 u117 117),(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6864 u35 35),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3786,Z7706,Z3786,Z3786⟩⟩,⟨⟨Z620,(R (R Z5252 u100 100) u114 114),Z620,Z620⟩,⟨(R (R Z1761 u100 100) u114 114),Z6172,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7011,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4764 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z922 27),Z5511,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨Z3322,(R Z7325 u35 35),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z309 7),Z4926,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R Z5640 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u124 Z2271 124),(R Z6788 u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3551,Z7564,Z3551,Z3551⟩⟩,⟨⟨Z486,(R (R (R Z5137 u84 84) u100 100) u127 127),Z486,Z486⟩,⟨(R Z1497 u94 94),(R (R Z5853 u114 114) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6886 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3875,(R Z7779 u35 35),Z3875,Z3875⟩⟩,⟨⟨Z696,(R Z5300 u114 114),Z696,Z696⟩,⟨Z1837,Z6244,Z1837,Z1837⟩,⟨Z2850,Z7062,Z2850,Z2850⟩,Z4430⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z5559,Z980,Z980⟩,⟨Z2151,Z6668,Z2151,Z2151⟩,⟨Z3376,(R Z7411 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z339 7),(R Z4978 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,(R (R Z5679 u100 100) u127 127),Z1228,Z1228⟩,⟨Z2344,Z6809,Z2344,Z2344⟩,⟨Z3613,(R Z7605 u35 35),Z3613,Z3613⟩⟩,⟨⟨Z547,(R (R Z5166 u84 84) u114 114),Z547,Z547⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z6008,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2645,Z6909,Z2645,Z2645⟩,⟨Z4022,(R Z7821 u35 35),Z4022,Z4022⟩⟩,⟨⟨(R u71 Z742 71),Z5349,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6320 u80 80),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2923,Z7158,Z2923,Z2923⟩,Z4518⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4861,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1044,(R Z5593 u100 100),Z1044,Z1044⟩,⟨Z2196,Z6729,Z2196,Z2196⟩,⟨Z3430,(R Z7455 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R Z5064 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R Z5731 u127 127),Z1322,Z1322⟩,⟨Z2403,Z6831,Z2403,Z2403⟩,⟨Z3719,Z7630,Z3719,Z3719⟩⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1695 65),Z6080,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2676,Z6946,Z2676,Z2676⟩,(R Z4156 u84 84)⟩,⟨⟨Z784,(R Z5376 u114 114),Z784,Z784⟩,⟨(R Z1973 u118 118),Z6400,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z7221,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4646 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z828 1),Z5382,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1986 7),Z6428,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7241 u35 35),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4869,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5605,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2217,Z6744,Z2217,Z2217⟩,⟨Z3447,(R (R Z7468 u35 35) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z421 65),(R Z5078 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R (R Z5749 u117 117) u127 127),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2413,Z6838,Z2413,Z2413⟩,⟨Z3737,(R Z7671 u35 35),Z3737,Z3737⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R Z5202 u114 114),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1706,Z6104,Z1706,Z1706⟩,⟨(R u54 Z2722 54),Z6965,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4740,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R Z5403 u114 114),Z885,Z885⟩,⟨Z2054,Z6500,Z2054,Z2054⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7280,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨Z292,(R (R Z4909 u84 84) u100 100),Z292,Z292⟩,⟨Z1108,Z5627,Z1108,Z1108⟩,⟨Z2242,Z6762,Z2242,Z2242⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩,⟨⟨Z469,(R (R Z5123 u84 84) u117 117),Z469,Z469⟩,⟨(R u28 Z1408 28),(R Z5822 u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2461,Z6869,Z2461,Z2461⟩,⟨Z3823,Z7721,Z3823,Z3823⟩⟩,⟨⟨Z647,(R Z5267 u127 127),Z647,Z647⟩,⟨(R (R Z1814 u100 100) u103 103),Z6192,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2825,Z7022,Z2825,Z2825⟩,Z4369⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4792,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5517 u117 117),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u121 Z2112 121),Z6608,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3333,Z7347,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z318 71),Z4942,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5647 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2281,Z6794,Z2281,Z2281⟩,⟨Z3583,(R Z7581 u35 35),Z3583,Z3583⟩⟩,⟨⟨Z492,(R Z5145 u84 84),Z492,Z492⟩,⟨Z1557,Z5960,Z1557,Z1557⟩,⟨(R u57 Z2521 57),Z6892,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3884,Z7785,Z3884,Z3884⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5333,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1876,(R Z6268 u35 35),Z1876,Z1876⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7074 u80 80),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4840 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),(R Z5571 u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2166,Z6700,Z2166,Z2166⟩,⟨Z3386,(R Z7418 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z344 7),(R Z4991 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5692 u100 100) u127 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u126 Z2382 126),Z6814,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3689,(R Z7614 u35 35),Z3689,Z3689⟩⟩,⟨⟨Z553,(R (R Z5174 u84 84) u117 117),Z553,Z553⟩,⟨(R u28 Z1623 28),Z6028,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2655,Z6923,Z2655,Z2655⟩,⟨(R Z4046 u127 127),(R Z7830 u35 35),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5355 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u54 Z1927 54),(R Z6340 u80 80),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2947 57),(R Z7196 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4662,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z5386 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1997 7),Z6444,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7259,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4882 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5611 u114 114),Z1076,Z1076⟩,⟨Z2224,(R Z6749 u80 80),Z2224,Z2224⟩,⟨Z3471,(R Z7475 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5084 u84 84) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5779 u117 117),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2426,Z6852,Z2426,Z2426⟩,⟨Z3758,Z7675,Z3758,Z3758⟩⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨Z1724,Z6120,Z1724,Z1724⟩,⟨Z2735,Z6974,Z2735,Z2735⟩,(R (R Z4188 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4752 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5408 u117 117),Z907,Z907⟩,⟨Z2072,Z6524,Z2072,Z2072⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7294 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z296,(R Z4914 u84 84),Z296,Z296⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5632 u114 114),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2247,Z6776,Z2247,Z2247⟩,⟨Z3521,Z7535,Z3521,Z3521⟩⟩,⟨⟨Z477,(R (R Z5128 u84 84) u100 100),Z477,Z477⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5832 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6875,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3833,Z7770,Z3833,Z3833⟩⟩,⟨⟨Z652,(R Z5279 u114 114),Z652,Z652⟩,⟨Z1830,Z6216,Z1830,Z1830⟩,⟨Z2829,(R Z7046 u35 35),Z2829,Z2829⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4796,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,(R Z5524 u100 100),Z973,Z973⟩,⟨(R u121 Z2121 121),(R Z6640 u35 35),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R Z4951 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R Z5655 u100 100),Z1203,Z1203⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩,⟨⟨Z523,(R (R Z5151 u84 84) u114 114),Z523,Z523⟩,⟨Z1569,Z5976,Z1569,Z1569⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,⟨Z3986,Z7791,Z3986,Z3986⟩⟩,⟨⟨(R u7 Z713 7),Z5342,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1888,Z6288,Z1888,Z1888⟩,⟨Z2884,Z7101,Z2884,Z2884⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4846 u100 100),Z161,Z161⟩,⟨Z989,(R Z5585 u127 127),Z989,Z989⟩,⟨Z2180,Z6713,Z2180,Z2180⟩,⟨Z3413,(R Z7428 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z366 71),(R Z5020 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),(R Z5699 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2390 126),Z6818,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3696,Z7619,Z3696,Z3696⟩⟩,⟨⟨Z557,(R (R (R Z5179 u84 84) u114 114) u117 117),Z557,Z557⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6044 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2660,(R Z6932 u80 80),Z2660,Z2660⟩,(R Z4136 u84 84)⟩,⟨⟨Z771,(R (R Z5362 u100 100) u127 127),Z771,Z771⟩,⟨Z1951,Z6356,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7200 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4682 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5391 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2035,Z6464,Z2035,Z2035⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),(R Z7265 u35 35),(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4890 u114 114) u117 117),Z247,Z247⟩,⟨Z1082,Z5617,Z1082,Z1082⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z3489,Z7493,Z3489,Z3489⟩⟩,⟨⟨Z440,(R Z5108 u84 84),Z440,Z440⟩,⟨(R u27 Z1367 27),Z5799,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2440,Z6858,Z2440,Z2440⟩,⟨Z3763,Z7701,Z3763,Z3763⟩⟩,⟨⟨Z609,(R Z5243 u117 117),Z609,Z609⟩,⟨Z1756,Z6148,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7003,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4759 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z5414 u117 117) u127 127),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6576 u35 35),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3319,(R Z7303 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z304 7),Z4921,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5637 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R Z6785 u80 80),Z2255,Z2255⟩,⟨Z3546,Z7552,Z3546,Z3546⟩⟩,⟨⟨Z482,(R (R (R Z5132 u84 84) u100 100) u114 114),Z482,Z482⟩,⟨Z1487,(R Z5847 u117 117),Z1487,Z1487⟩,⟨Z2491,Z6883,Z2491,Z2491⟩,⟨Z3861,(R Z7776 u35 35),Z3861,Z3861⟩⟩,⟨⟨Z663,(R Z5291 u127 127),Z663,Z663⟩,⟨Z1834,Z6232,Z1834,Z1834⟩,⟨Z2837,Z7055,Z2837,Z2837⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,Z5551,Z977,Z977⟩,⟨(R u121 Z2128 121),Z6656,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7384,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z336 7),Z4972,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5672 u100 100),Z1222,Z1222⟩,⟨Z2326,Z6805,Z2326,Z2326⟩,⟨Z3608,Z7601,Z3608,Z3608⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5161 u84 84) u117 117),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5996,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R Z2637 u35 35),Z6900,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z4010,(R Z7801 u35 35),Z4010,Z4010⟩⟩,⟨⟨(R u7 Z720 7),(R Z5346 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R Z6304 u80 80),Z1897,Z1897⟩,⟨Z2910,Z7126,Z2910,Z2910⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z166,(R Z4855 u117 117),Z166,Z166⟩,⟨Z1027,(R Z5590 u100 100),Z1027,Z1027⟩,⟨(R Z2187 u122 122),(R Z6724 u35 35),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3424,(R Z7442 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z387,(R Z5047 u117 117),Z387,Z387⟩,⟨Z1288,(R (R Z5706 u100 100) u127 127),Z1288,Z1288⟩,⟨Z2396,Z6824,Z2396,Z2396⟩,⟨Z3712,Z7624,Z3712,Z3712⟩⟩,⟨⟨(R u28 Z563 28),(R Z5184 u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1689 65),Z6060,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z6939 u35 35) u80 80),Z2666,Z2666⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z780,Z5373,Z780,Z780⟩,⟨Z1963,Z6380,Z1963,Z1963⟩,⟨(R u121 Z2960 121),Z7213,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4712 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z875,(R Z5396 u127 127),Z875,Z875⟩,⟨Z2044,Z6480,Z2044,Z2044⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z7274 u35 35),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z270,(R Z4904 u84 84),Z270,Z270⟩,⟨(R u54 Z1089 54),Z5622,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2238,Z6758,Z2238,Z2238⟩,⟨Z3498,Z7497,Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z5117 u84 84),Z459,Z459⟩,⟨(R u28 (R u27 Z1399 27) 28),(R (R Z5813 u117 117) u127 127),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6865 u35 35),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3787,(R Z7712 u35 35),Z3787,Z3787⟩⟩,⟨⟨Z621,Z5259,Z621,Z621⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6176 u80 80),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7014,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4278⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4768,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z926 27),Z5512,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u57 Z2086 57),Z6592,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3324,Z7326,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z310 7),Z4928,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),(R (R Z5642 u114 114) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u124 Z2274 124),(R Z6789 u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3563,Z7567,Z3563,Z3563⟩⟩,⟨⟨Z487,(R Z5138 u84 84),Z487,Z487⟩,⟨(R Z1498 u94 94),(R (R Z5857 u114 114) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6887,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3880,(R Z7780 u35 35),Z3880,Z3880⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5302 u114 114) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1838,Z6248,Z1838,Z1838⟩,⟨Z2851,Z7064,Z2851,Z2851⟩,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4835,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z981 28),Z5561,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6672,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,(R Z7414 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z340 7),Z4983,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5680 u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2346,Z6810,Z2346,Z2346⟩,⟨Z3620,Z7606,Z3620,Z3620⟩⟩,⟨⟨Z548,(R (R Z5168 u84 84) u117 117),Z548,Z548⟩,⟨Z1606,Z6012,Z1606,Z1606⟩,⟨Z2646,Z6911,Z2646,Z2646⟩,⟨Z4023,(R Z7823 u35 35),Z4023,Z4023⟩⟩,⟨⟨(R u71 Z745 71),(R Z5351 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z6324 u35 35) u80 80),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7182,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4524⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4863,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1046,(R (R Z5594 u100 100) u117 117),Z1046,Z1046⟩,⟨(R Z2210 u35 35),Z6731,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3441,(R Z7456 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z404 1),(R Z5066 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5739 u114 114) u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2404,(R Z6832 u35 35),Z2404,Z2404⟩,⟨Z3721,Z7632,Z3721,Z3721⟩⟩,⟨⟨Z574,(R (R Z5191 u84 84) u127 127),Z574,Z574⟩,⟨(R u65 Z1698 65),Z6084,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2682,Z6951,Z2682,Z2682⟩,(R Z4160 u84 84)⟩,⟨⟨Z811,Z5377,Z811,Z811⟩,⟨(R Z1974 u118 118),Z6404,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7223,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4618 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4648 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z830 1),Z5383,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1987 7),Z6432,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7242,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4871,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u87 87) u117 117),Z5608,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2220,Z6745,Z2220,Z2220⟩,⟨Z3454,(R (R Z7469 u35 35) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z422 65),(R Z5079 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5754,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2415,Z6848,Z2415,Z2415⟩,⟨Z3754,(R Z7672 u35 35),Z3754,Z3754⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5203,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,⟨(R u54 Z2723 54),Z6967,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R Z5404 u114 114) u117 117),Z887,Z887⟩,⟨Z2055,(R Z6508 u35 35),Z2055,Z2055⟩,⟨Z3231,Z7282,Z3231,Z3231⟩⟩,⟨⟨Z293,(R Z4911 u84 84),Z293,Z293⟩,⟨Z1114,(R Z5628 u117 117),Z1114,Z1114⟩,⟨Z2243,Z6763,Z2243,Z2243⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨Z470,(R Z5124 u84 84),Z470,Z470⟩,⟨(R (R u28 Z1420 28) u60 60),(R (R Z5824 u114 114) u117 117),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2463,Z6871,Z2463,Z2463⟩,⟨Z3824,Z7722,Z3824,Z3824⟩⟩,⟨⟨Z649,(R Z5271 u114 114),Z649,Z649⟩,⟨(R (R Z1816 u100 100) u103 103),Z6200,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2826,Z7029,Z2826,Z2826⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4793 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5518,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2115 121),Z6628,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z7351,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z319 71),(R Z4946 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5649 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u124 Z2284 124),Z6795,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3585,Z7582,Z3585,Z3585⟩⟩,⟨⟨Z493,(R Z5148 u84 84),Z493,Z493⟩,⟨(R u27 Z1558 27),Z5964,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3885,Z7786,Z3885,Z3885⟩⟩,⟨⟨Z705,(R Z5336 u117 117),Z705,Z705⟩,⟨Z1877,Z6272,Z1877,Z1877⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7076 u80 80),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4842 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R Z5577 u117 117),Z986,Z986⟩,⟨Z2173,Z6704,Z2173,Z2173⟩,⟨Z3388,(R Z7419 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z361 71),(R Z4994 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),Z6815,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3690,(R Z7615 u35 35),Z3690,Z3690⟩⟩,⟨⟨(R u28 Z554 28),(R Z5175 u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6032,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2656,Z6924,Z2656,Z2656⟩,⟨(R Z4052 u84 84),(R Z7832 u35 35),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5357 u100 100) u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1928,(R Z6344 u80 80),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7197 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4670 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5387,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,Z6448,Z2030,Z2030⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7261,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5612,Z1077,Z1077⟩,⟨Z2226,Z6750,Z2226,Z2226⟩,⟨Z3472,Z7489,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5087 u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u27 Z1350 27) 28),(R Z5783 u117 117),(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2427,Z6854,Z2427,Z2427⟩,⟨Z3759,Z7697,Z3759,Z3759⟩⟩,⟨⟨Z603,(R Z5231 u117 117),Z603,Z603⟩,⟨Z1726,Z6124,Z1726,Z1726⟩,⟨Z2738,Z6976,Z2738,Z2738⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4755 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u84 84),Z5409,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2076,Z6528,Z2076,Z2076⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7298 u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4915 u84 84) u114 114),Z297,Z297⟩,⟨(R (R Z1127 u94 94) u118 118),Z5633,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2249,Z6777,Z2249,Z2249⟩,⟨Z3522,(R Z7539 u35 35),Z3522,Z3522⟩⟩,⟨⟨Z478,(R (R Z5129 u84 84) u100 100),Z478,Z478⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5834 u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6876,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3835,Z7771,Z3835,Z3835⟩⟩,⟨⟨Z653,Z5285,Z653,Z653⟩,⟨Z1831,Z6220,Z1831,Z1831⟩,⟨Z2830,Z7047,Z2830,Z2830⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4798 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R (R Z5531 u100 100) u127 127),Z974,Z974⟩,⟨(R u121 Z2123 121),(R Z6644 u35 35),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,Z7371,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4966,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1205,(R Z5663 u100 100),Z1205,Z1205⟩,⟨Z2310,Z6801,Z2310,Z2310⟩,⟨Z3593,Z7587,Z3593,Z3593⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z5153 u84 84) u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1577,Z5980,Z1577,Z1577⟩,⟨Z2620,Z6897,Z2620,Z2620⟩,⟨Z3998,(R Z7798 u35 35),Z3998,Z3998⟩⟩,⟨⟨(R u7 Z714 7),Z5343,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,Z6292,Z1893,Z1893⟩,⟨Z2885,Z7105,Z2885,Z2885⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨Z162,Z4852,Z162,Z162⟩,⟨(R u28 Z990 28),(R Z5587 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2183 u122 122),Z6714,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3415,(R Z7438 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z367 71),Z5024,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R (R Z5701 u100 100) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2391 126),Z6821,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z7620,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z5180 u84 84) u114 114),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6048,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2661,(R Z6933 u80 80),Z2661,Z2661⟩,(R Z4138 u84 84)⟩,⟨⟨Z774,Z5368,Z774,Z774⟩,⟨Z1952,Z6360,Z1952,Z1952⟩,⟨(R u121 Z2957 121),Z7202,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4684 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5392,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2038,(R Z6468 u35 35),Z2038,Z2038⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7266,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z267,(R Z4891 u114 114),Z267,Z267⟩,⟨(R u54 Z1083 54),(R Z5619 u114 114),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2235,Z6755,Z2235,Z2235⟩,⟨Z3491,(R Z7494 u35 35),Z3491,Z3491⟩⟩,⟨⟨Z452,(R (R Z5111 u84 84) u117 117),Z452,Z452⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5801 u127 127),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6862,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3776,Z7702,Z3776,Z3776⟩⟩,⟨⟨Z615,(R Z5246 u127 127),Z615,Z615⟩,⟨(R (R Z1759 u100 100) u114 114),Z6160,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7005,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4221⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4761 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z5416 u127 127),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R Z2080 u103 103),Z6580,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3320,Z7307,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z305 7),Z4923,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5638 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2257,(R (R Z6786 u35 35) u80 80),Z2257,Z2257⟩,⟨Z3547,Z7555,Z3547,Z3547⟩⟩,⟨⟨Z483,(R (R (R Z5134 u84 84) u100 100) u117 117),Z483,Z483⟩,⟨(R Z1495 u94 94),(R (R Z5849 u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2501 u128 128),Z6884,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3866,(R Z7777 u35 35),Z3866,Z3866⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5292 u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1835,(R Z6236 u80 80),Z1835,Z1835⟩,⟨Z2839,Z7059,Z2839,Z2839⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4831,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z978 28),Z5552,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2131,Z6660,Z2131,Z2131⟩,⟨Z3373,(R Z7398 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z337 7),(R Z4975 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,(R Z5673 u100 100),Z1223,Z1223⟩,⟨Z2330,Z6806,Z2330,Z2330⟩,⟨Z3609,Z7602,Z3609,Z3609⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5164 u84 84) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6000,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2638 u35 35),(R Z6902 u80 80),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z4014,(R Z7818 u35 35),Z4014,Z4014⟩⟩,⟨⟨(R u7 Z722 7),Z5347,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,(R Z6308 u80 80),Z1902,Z1902⟩,⟨Z2911,Z7139,Z2911,Z2911⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨Z178,Z4856,Z178,Z178⟩,⟨Z1032,(R Z5591 u100 100),Z1032,Z1032⟩,⟨Z2189,Z6725,Z2189,Z2189⟩,⟨Z3425,(R Z7453 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R Z5057 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),Z5712,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z6827,Z2401,Z2401⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩,⟨⟨Z564,(R (R Z5186 u84 84) u127 127),Z564,Z564⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6940 u80 80),Z2669,Z2669⟩,(R Z4150 u84 84)⟩,⟨⟨Z782,Z5374,Z782,Z782⟩,⟨Z1965,Z6392,Z1965,Z1965⟩,⟨(R u121 Z2961 121),Z7218,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4598 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4720 u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R Z5397 u114 114),Z877,Z877⟩,⟨Z2047,Z6484,Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7275 u35 35),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z287,(R Z4905 u84 84),Z287,Z287⟩,⟨(R u54 Z1092 54),(R Z5624 u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2239,Z6759,Z2239,Z2239⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩,⟨⟨Z461,(R Z5118 u84 84),Z461,Z461⟩,⟨(R u28 (R u27 Z1400 27) 28),(R Z5815 u127 127),(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6866 u35 35),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3789,Z7718,Z3789,Z3789⟩⟩,⟨⟨Z623,Z5261,Z623,Z623⟩,⟨(R (R Z1764 u100 100) u114 114),Z6180,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7015,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4778 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z940,Z5513,Z940,Z940⟩,⟨(R u57 Z2089 57),Z6596,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z7328,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z315 7),Z4929,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),(R Z5643 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2275,(R Z6790 u80 80),Z2275,Z2275⟩,⟨Z3575,Z7572,Z3575,Z3575⟩⟩,⟨⟨Z488,(R Z5141 u84 84),Z488,Z488⟩,⟨Z1499,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1499,Z1499⟩,⟨(R (R Z2506 u80 80) u128 128),Z6888,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3881,Z7782,Z3881,Z3881⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5307 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1871,Z6252,Z1871,Z1871⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7068 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4837 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R Z5562 u117 117),Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),Z6680,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3382,(R Z7415 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z341 7),Z4984,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5683 u100 100) u117 117),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2347,(R Z6811 u35 35),Z2347,Z2347⟩,⟨Z3661,Z7609,Z3661,Z3661⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z5171 u84 84) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1611 28),Z6016,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2647,Z6912,Z2647,Z2647⟩,⟨(R Z4026 u114 114),(R Z7825 u35 35),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5352 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6328 u80 80),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7193 u80 80),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4528⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4864 u117 117),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1047,(R (R Z5597 u100 100) u127 127),Z1047,Z1047⟩,⟨Z2212,(R Z6733 u80 80),Z2212,Z2212⟩,⟨Z3443,(R Z7457 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z405 1),(R Z5068 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5740 u114 114),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2407,Z6833,Z2407,Z2407⟩,⟨Z3722,Z7637,Z3722,Z3722⟩⟩,⟨⟨Z576,(R Z5196 u100 100),Z576,Z576⟩,⟨(R u65 Z1700 65),Z6092,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2685,Z6953,Z2685,Z2685⟩,(R Z4162 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5378 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1975 u118 118),Z6408,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,Z7224,Z3018,Z3018⟩,Z4624⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29816 ok29816)
